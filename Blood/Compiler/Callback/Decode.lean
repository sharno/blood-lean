import Blood.Compiler.Link
import Blood.Compiler.Machine

/-! Reconstruct a call to a non-escaping unary callback from the checked
graphs of the caller, driver and literal. The driver is allowed any positive
number of successive invocations. The literal itself may branch and loop. -/
namespace Blood.Compiler.Callback

/-- A source of an argument for the literal's renumbered graph. -/
inductive Input where
  /-- The enclosing formal with this original local number. -/
  | capture (id : Nat)
  /-- The scalar passed by the driver on this invocation. -/
  | argument
deriving DecidableEq

/-- The information needed to run a checked callback chain. -/
structure Plan where
  /-- Enclosing formal used as the first scalar argument. -/
  first : Nat
  /-- Local indices in the exact order of the capture operands. -/
  captures : List Nat
  /-- The checked body in capture-first order. -/
  body : Body
  /-- Number of invocations after the first one. -/
  remaining : Nat
deriving DecidableEq

/-- Only the final input changes between repeated invocations. -/
def Plan.inputs (p : Plan) : List Input := p.captures.map Input.capture ++ [.argument]

/-- Resolve the callback type in the *local* type table. -/
def unary (b : Body) (place : Place) : Bool :=
  match b.typeOf place with
  | some (.closure [(.view, t)] u false) =>
    b.types[t]? == some (.int false 64) && b.types[u]? == some (.int false 64)
  | none | some .unit | some .never | some .bool | some (.int ..) | some .text |
    some (.array ..) | some (.named ..) | some (.view _) | some (.mut _) | some (.slice _) |
    some (.closure ..) |
    some (.float _) | some (.param _) | some (.tuple _) | some (.simd ..) |
    some (.buf _) | some (.fn ..) | some (.variant ..) | some (.infer _) => false

/-- Every read in the outer pair of graphs is shared. A callback cannot
be stored in memory or appear in a result or failure payload. -/
def interface (b : Body) : Bool :=
  b.routed && b.checkEffects && b.errors.isEmpty && b.types.all b.supports &&
    b.types[b.result]? == some (.int false 64) && b.binders.all (· == .view) &&
    b.changes.all List.isEmpty && b.origins == [[]]

/-- The driver must pass the last result to the next invocation and
return the final result. Neither storing the callback nor returning it is
part of this grammar. -/
def chain (b : Body) (result : Nat) : List Op → Nat → Bool
  | [], src => src == result
  | .invoke dst 1 [.temp arg] [.view] :: rest, src =>
    arg == src && b.typeOf (temp dst) == some (.int false 64) && chain b result rest dst
  | .invoke .. :: _, _ | .read .. :: _, _ | .call .. :: _, _ | .closure .. :: _, _ |
    .pure .. :: _, _ | .fill .. :: _, _ | .make .. :: _, _ | .bind .. :: _, _ |
    .intrinsic .. :: _, _ | .enter .. :: _, _ | .leave .. :: _, _ | .scopeEnd .. :: _, _ => false

/-- Find a single forwarding driver with one or more calls to its
second formal. The count excludes the first call. -/
def driver (proc : Procedure) : Option Nat := do
  let b := proc.outer.body
  let [⟨.read src ⟨⟨.local 0, []⟩, .value, .copy⟩ :: head :: tail, .ret result⟩] := b.blocks | none
  guard (proc.literals.isEmpty && interface b && b.binders == [.view, .view] &&
    b.typeOf (slot 0) == some (.int false 64) && unary b (slot 1) &&
    b.typeOf (temp src) == some (.int false 64) && b.termOK (.ret result) &&
    chain b result (head :: tail) src)
  return tail.length

/-- Resolve only unprojected shared capture sites. -/
def capture : Site → Option Nat
  | ⟨⟨.local i, []⟩, .view, .read⟩ => some i
  | ⟨⟨.local _, _⟩, _, _⟩ | ⟨⟨.temp _, _⟩, _, _⟩ | ⟨⟨.arena _, _⟩, _, _⟩ => none

/-- Recheck the independent records of capture order and the mapping the
compiler used when checking the literal as a separate graph. -/
def ordered (lit : Literal) (ids : List Nat) (arity : Nat := 1) : Bool :=
  let inputs := ids ++ lit.params
  lit.captures == ids && lit.params.length == arity && lit.modes == List.replicate ids.length .view &&
    lit.order.take inputs.length == inputs && decide lit.order.Nodup &&
    lit.order.length == lit.body.locals.length &&
    lit.order.all (fun i => decide (i < lit.order.length)) &&
    lit.body.binders == List.replicate inputs.length .view

/-- Resolve the actual declaration selected by the caller's slot.
Duplicate matches are ambiguous and rejected. -/
def resolve (program : List Procedure) (owner : Decl) (call : Call) : Option Procedure := do
  let row ← owner.slots[call.target]?
  let [proc] := program.filter (fun d => d.outer.row == row) | none
  guard (call.contract == proc.outer.body.contract && call.modes == proc.outer.body.binders)
  return proc

/-- Decode the two outer graphs. The literal's operand and lifetime
obligations are discharged separately before granting the safety theorem. -/
def decode (program : List Procedure) (owner : Procedure) : Option Plan := do
  let b := owner.outer.body
  let [⟨[.read src ⟨⟨.local first, []⟩, .value, .copy⟩, .closure fnReg literal sites,
    .call dst call], .ret result⟩] := b.blocks | none
  guard (interface b && dst == result && b.termOK (.ret result) && src != fnReg &&
    b.typeOf (temp src) == some (.int false 64) && unary b (temp fnReg) &&
    call.args == [.temp src, .temp fnReg])
  let proc ← resolve program owner.outer call
  let remaining ← driver proc
  let lit ← owner.literals[literal]?
  let ids ← sites.mapM capture
  guard (ordered lit ids)
  return ⟨first, ids, lit.body, remaining⟩

/-- An independent account of all driver actions. The indices express
the exact register threaded through the invocation chain. -/
inductive Invokes : List Op → Nat → Nat → Prop where
  /-- The result is the last computed value. -/
  | done (r : Nat) : Invokes [] r r
  /-- The only possible next effect is a call on the callback formal. -/
  | next {rest : List Op} {src dst result : Nat} : Invokes rest dst result →
    Invokes (.invoke dst 1 [.temp src] [.view] :: rest) src result

theorem chain_invokes {b : Body} {ops : List Op} {src result : Nat}
    (ok : chain b result ops src = true) : Invokes ops src result := by
  induction ops generalizing src with
  | nil =>
    simp [chain] at ok
    exact ok ▸ .done src
  | cons op rest ih =>
    rw [chain.eq_def] at ok
    split at ok <;> try contradiction
    rename_i dst arg tail shape
    obtain ⟨rfl, rfl⟩ := List.cons.inj shape
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl, _⟩, more⟩ := ok
    exact .next (ih more)

/-- Every successful driver decode witnesses the exact instructions of
the raw body. Every use of the closure is a synchronous invocation. -/
theorem driver_shape {proc : Procedure} {n : Nat} (ok : driver proc = some n) :
    ∃ src ops result, proc.outer.body.blocks =
      [⟨.read src ⟨⟨.local 0, []⟩, .value, .copy⟩ :: ops, .ret result⟩] ∧
      Invokes ops src result ∧ ops.length = n + 1 := by
  simp only [driver, Option.bind_eq_bind] at ok
  split at ok <;> try contradiction
  rename_i src head tail result shape
  simp [guard] at ok
  split at ok <;> try contradiction
  rename_i valid
  have count : tail.length = n := Option.some.inj ok
  exact ⟨src, head :: tail, result, shape, chain_invokes valid.2, by simp [count]⟩

end Blood.Compiler.Callback
