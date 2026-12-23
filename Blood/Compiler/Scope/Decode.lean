import Blood.Compiler.Scope.Worker
import Blood.Compiler.Callback.Link

/-! Decode the compiler's scoped-task probe graphs. Task roles come from
the named resolver environment. Neither the order of definitions nor a
particular numbering of slots or closure literals is assumed. -/
namespace Blood.Compiler.Scope

/-- Role of a call in the parent dependency environment. -/
def role (p : ScopedProc) (slotId : Nat) : Option TaskRole :=
  (p.proc.outer.slots[slotId]?).bind (p.roles[·]?)

/-- Resolve each type by its nominal definition. -/
def hasType (p : ScopedProc) (place : Place) (expected : TaskRole) : Bool :=
  match p.proc.outer.typeAt place with
  | some (.nominal row) => p.roles[row]? == some expected
  | none | some .unit | some .word | some .bool | some .text | some (.view _) |
    some (.slice _) | some (.array ..) => false

/-- The scheduler receives a nullary non-failing closure returning unit. -/
def jobType (b : Body) (id : Nat) : Bool :=
  match b.typeOf (temp id) with
  | some (.closure [] t false) => b.types[t]? == some .unit
  | none | some .unit | some .never | some .bool | some (.int ..) | some .text |
    some (.array ..) | some (.named ..) | some (.mut _) | some (.slice _) |
    some (.view _) | some (.closure ..) |
    some (.float _) | some (.param _) | some (.tuple _) | some (.simd ..) |
    some (.buf _) | some (.fn ..) | some (.variant ..) | some (.infer _) => false

/-- Verify the body and the mapping from captured sites to worker inputs. -/
def worker (p : ScopedProc) (fuel id : Nat) (sites : List Site) : Option Worker := do
  let lit ← p.proc.literals[id]?
  let ids ← sites.mapM Callback.capture
  guard (Callback.ordered lit ids 0 &&
    ids.all (fun i => p.proc.outer.typeAt (slot i) == some .word))
  let b := lit.body
  let v ← Compiler.verify b fuel
  if scalar : b.scalarBody then
    if typed : b.binders == List.replicate ids.length .view && b.types[b.result]? == some .unit &&
        (List.range ids.length).all (fun i => b.typeOf (slot i) == some (.int false 64)) then
      have types : b.binders = List.replicate ids.length .view ∧
          b.types[b.result]? = some .unit ∧
          ∀ i, i < ids.length → b.typeOf (slot i) = some (.int false 64) := by
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at typed
        exact ⟨typed.1.1, typed.1.2, typed.2⟩
      return ⟨ids, b, v, scalar, types⟩
    else none
  else none

private def spawn (p : ScopedProc) (fuel src frame reg id : Nat) (sites : List Site)
    (dst : Nat) (call : Call) (handle saved : Nat) : Option Command := do
  let b := p.proc.outer.body
  guard (role p call.target == some .fork && hasType p (slot frame) .frame &&
    b.typeOf (slot frame) == b.typeOf (temp src) && jobType b reg &&
    call.args == [.site (Callback.site frame), .temp reg] && call.modes == [.view, .view] &&
    hasType p (temp dst) .task && dst == saved && b.typeOf (slot handle) == b.typeOf (temp dst))
  let w ← worker p fuel id sites
  return .fork ⟨frame⟩ ⟨handle⟩ w

private def release (p : ScopedProc) (src : Nat) (use : Site) (dst : Nat) (call : Call) :
    Option Command := do
  let ⟨.local i, []⟩ := use.place | none
  let b := p.proc.outer.body
  guard (b.typeOf (temp src) == b.typeOf (slot i) && b.typeOf (temp dst) == some .unit)
  match ← role p call.target with
  | .cancel =>
    guard (hasType p (slot i) .task && use.how == .value && use.release == .take &&
      call.args == [.temp src] && call.modes == [.move])
    return .cancel ⟨i⟩
  | .join =>
    guard (hasType p (slot i) .frame && use == Callback.site i &&
      call.args == [.site use] && call.modes == [.view])
    return .join ⟨i⟩
  | .task | .frame | .other | .fork => none

private def scalar (b : Body) (op : Op) : Option Command := do
  guard (b.opOK op)
  match op with
  | .pure dst (.bits n) [] _ =>
    if h : n < 2^64 then return .literal dst ⟨n, h⟩ else none
  | .read dst ⟨⟨.local i, []⟩, .value, .copy⟩ =>
    guard (b.typeOf (slot i) == some (.int false 64))
    return .read i dst
  | .fill ⟨.local i, []⟩ src =>
    guard (b.typeOf (slot i) == some (.int false 64))
    return .fill src i
  | .scopeEnd ids => return .clear ids
  | .closure .. | .invoke .. | .intrinsic .. | .call .. | .make .. | .read .. |
    .fill .. | .bind .. | .enter .. | .leave .. | .pure .. => none

/-- Combine each frame construction, fork, cancel or scope exit with the
immediately preceding operand preparation and any linear handle binding.
There are no intervening parent accesses within these groups. -/
def commands (p : ScopedProc) (fuel : Nat) : List Op → Option (List Command)
  | [] => some []
  | .make reg (.record shape []) [] :: .fill ⟨.local frame, []⟩ src :: rest => do
    let b := p.proc.outer.body
    guard (reg == src && b.temps[reg]? == some shape && b.locals[frame]? == some shape &&
      hasType p (slot frame) .frame)
    return .enter ⟨frame⟩ :: (← commands p fuel rest)
  | .read src ⟨⟨.local frame, []⟩, .view, .read⟩ :: .closure reg id sites ::
      .call dst call :: .fill ⟨.local handle, []⟩ saved :: rest => do
    let cmd ← spawn p fuel src frame reg id sites dst call handle saved
    return cmd :: (← commands p fuel rest)
  | .read src use :: .call dst call :: rest => do
    let cmd ← release p src use dst call
    return cmd :: (← commands p fuel rest)
  | op :: rest => do
    let cmd ← scalar p.proc.outer.body op
    return cmd :: (← commands p fuel rest)

/-- Closed, straight-line parent. The worker bodies may contain arbitrary
control flow accepted by the scalar verifier. -/
structure Plan where
  /-- Grouped task and scalar actions. -/
  actions : List Command
  /-- Result register from the raw terminator. -/
  result : Nat

/-- Reject unrecognized instructions or incomplete protocols. -/
def decode (p : ScopedProc) (fuel : Nat) : Option Plan := do
  let b := p.proc.outer.body
  let [⟨ops, .ret dst⟩] := b.blocks | none
  guard (b.entry == 0 && b.binders.isEmpty && b.errors.isEmpty && b.checkEffects &&
    b.types.all b.supports && b.types[b.result]?.any Ty.bits && b.termOK (.ret dst))
  return ⟨← commands p fuel ops, dst⟩

/-- All parent cuts have to execute and the result may leave only after
all submitted jobs have joined. -/
structure Verified (p : ScopedProc) where
  /-- Search budget for worker invariants. -/
  fuel : Nat
  /-- Protocol decoded from the real instruction stream. -/
  plan : Plan
  /-- Exact parent and worker decoding. -/
  parsed : decode p fuel = some plan
  /-- Final parent state. -/
  final : State
  /-- Protocol checks succeed through the last operation. -/
  ran : run plan.actions initial = some final
  /-- Every frame is closed and every worker joined. -/
  joined : final.frames = [] ∧ final.children = []
  /-- A scalar return operand is available. -/
  result : (final.values (.temp plan.result)).isSome = true

/-- Type check and execute the finite parent protocol. -/
def verify (p : ScopedProc) (fuel : Nat) : Option (Verified p) := do
  match parsed : decode p fuel with
  | none => none
  | some plan =>
    match ran : run plan.actions initial with
    | none => none
    | some out =>
      if good : out.frames.isEmpty && out.children.isEmpty &&
          (out.values (.temp plan.result)).isSome then
        have h := Bool.and_eq_true_iff.mp good
        have j := Bool.and_eq_true_iff.mp h.1
        return ⟨fuel, plan, parsed, out, ran,
          ⟨List.isEmpty_iff.mp j.1, List.isEmpty_iff.mp j.2⟩, h.2⟩
      else none

end Blood.Compiler.Scope
