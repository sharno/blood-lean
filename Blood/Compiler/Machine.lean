import Blood.Compiler.Instructions

/-! A concrete deterministic machine for the scalar fragment. A live frame
pairs raw bits with a store of ownership and initialization tags. Stuck
execution is `none`. A trap is a separate, observable final state. -/
namespace Blood.Compiler.Machine

/-- Payloads and the access permissions that guard them. -/
structure Frame where
  /-- Occupancy of every represented slot. -/
  store : Store Place
  /-- Actual scalar values and slice lengths. -/
  memory : Memory

/-- Execute a list in order. A trap ends evaluation before the next operation. -/
def instructions : List Op → Frame → Option (Except Trap Frame)
  | [], f => some (.ok f)
  | op :: rest, f => do
    let s ← execute op f.store
    let a ← op.action
    match a.eval f.memory with
    | .error reason => some (.error reason)
    | .ok m => instructions rest ⟨s, m⟩

/-- Live control, a returned value with the final caller storage, or a trap. -/
inductive State where
  /-- About to execute a block. -/
  | live (pc : Nat) (frame : Frame)
  /-- The value and storage produced at the return boundary. -/
  | returned (value : Nat) (frame : Frame)
  /-- Runtime termination without a return. -/
  | trapped (reason : Trap)

/-- Only the encodings 0 and 1 are legal branch operands. -/
def dispatch (f : Frame) : Term → Option State
  | .jump i => some (.live i f)
  | .branch c a b =>
    match f.memory.reg c with
    | 0 => some (.live b f)
    | 1 => some (.live a f)
    | _ + 2 => none
  | .ret t => some (.returned (f.memory.reg t) f)
  | .trap => some (.trapped .explicit)
  | .raise .. | .unreachable => none

/-- One whole block from the supplied table, with all operand checks. -/
def step (b : Body) (i : Nat) (f : Frame) : Option State := do
  let block ← b.blocks[i]?
  match ← instructions block.ops f with
  | .error reason => return .trapped reason
  | .ok out =>
    if available block.term out.store then dispatch out block.term else none

/-- A bounded observation of an execution. Exhausting the observation
budget preserves live control, allowing the caller to resume exactly there. -/
def run (b : Body) : Nat → State → Option State
  | 0, st => some st
  | n + 1, .live i f => (step b i f).bind (run b n)
  | _ + 1, st@(.returned ..) | _ + 1, st@(.trapped _) => some st

/-- Two execution intervals give the same result as one uninterrupted
observation, even when a trap or return occurs in the first interval. -/
theorem run_add (b : Body) (st : State) (n extra : Nat) :
    (run b n st).bind (run b extra) = run b (n + extra) st := by
  induction n generalizing st with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add]
    cases st with
    | live pc f =>
      simp only [run]
      cases step b pc f with
      | none => rfl
      | some next => exact ih next
    | trapped | returned => cases extra <;> rfl

/-- Unique input identities from the graph layout. -/
def start (b : Body) (initial : Memory) : State :=
  .live b.entry ⟨b.start id, initial⟩

/-- The externally visible classification of a bounded run. -/
inductive Observation where
  /-- Control is still in the body. -/
  | running (pc : Nat)
  /-- Normal result. -/
  | value (bits : Nat)
  /-- A permitted runtime trap. -/
  | trap (reason : Trap)
deriving DecidableEq

/-- Project away the memory for executable examples. -/
def observe : State → Observation
  | .live pc _ => .running pc
  | .returned n _ => .value n
  | .trapped t => .trap t

/-- A live frame has a corresponding ownership execution. A normal exit
has a well-represented result, restores the formals and discharges all
temporary owners. No assumption about the number of loop visits is needed. -/
inductive Safe (b : Body) (initial : Memory) : State → Prop where
  /-- A reachable, initialized control state. -/
  | live {i f} :
      Arrives b runBlock (b.start id) i f.store → f.memory.Typed b →
      f.memory.length = initial.length → Safe b initial (.live i f)
  /-- A typed return and usable caller storage. -/
  | returned {n f ty} :
      b.types[b.result]? = some ty → ty.fits n → b.restored f.store = true →
      f.memory.Typed b → f.memory.length = initial.length → Safe b initial (.returned n f)
  /-- A trap does not resume the program. -/
  | trapped {t} : Safe b initial (.trapped t)

variable {b : Body} {initial : Memory} {f : Frame} {i : Nat} {ops : List Op} {s : Store Place}

/-- Concrete evaluation refines the ownership pass until it traps. -/
theorem instructions_safe (typed : ∀ op ∈ ops, b.opOK op = true)
    (scalar : ∀ op ∈ ops, b.scalarOp op = true) (valid : f.memory.Typed b)
    (checked : sequence ops f.store = some s) :
    (∃ reason, instructions ops f = some (.error reason)) ∨
    (∃ out, instructions ops f = some (.ok out) ∧ out.store = s ∧
      out.memory.Typed b ∧ out.memory.length = f.memory.length) := by
  induction ops generalizing f with
  | nil => exact .inr ⟨f, rfl, Option.some.inj checked, valid, rfl⟩
  | cons op tail ih =>
    rw [sequence, List.foldlM_cons] at checked
    obtain ⟨next, did, after⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨a, decoded, derivation⟩ := decode_action (typed op (by simp)) (scalar op (by simp))
    simp [instructions, did, decoded]
    cases h : a.eval f.memory with
    | error reason => exact .inl ⟨reason, rfl⟩
    | ok m =>
      obtain ⟨well, sizes⟩ := Action.preservation derivation valid h
      have more := ih (f := ⟨next, m⟩) (fun x hx => typed x (by simp [hx]))
        (fun x hx => scalar x (by simp [hx])) well after
      rcases more with stopped | ⟨out, ran, tags, good, len⟩
      · exact .inl stopped
      · exact .inr ⟨out, ran, tags, good, len.trans sizes⟩

private theorem dispatch_safe (v : Verified b) (body : b.scalarBody = true)
    (ran : Arrives b runBlock (b.start id) i f.store)
    {block : Block} {out : Frame} (found : b.blocks[i]? = some block)
    (ok : runBlock block f.store = some out.store)
    (valid : out.memory.Typed b) (sizes : out.memory.length = initial.length) :
    ∃ next, dispatch out block.term = some next ∧ Safe b initial next := by
  have term := (typed_block v.typed found).2
  cases e : block.term with
  | jump j => exact ⟨_, rfl, .live (.follow ran found ok (e ▸ .jump j)) valid sizes⟩
  | branch c a d =>
    have h : b.typeOf (temp c) = some .bool := by simpa [e, Body.termOK] using term
    have range : out.memory.reg c ≤ 1 := valid _ _ h rfl out.memory.reg
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp range with zero | one
    · exact ⟨.live d out, by simp [dispatch, zero], .live
        (.follow ran found ok (by rw [e]; exact .no)) valid sizes⟩
    · exact ⟨.live a out, by simp [dispatch, one], .live
        (.follow ran found ok (by rw [e]; exact .yes)) valid sizes⟩
  | ret t =>
    obtain ⟨ret, _⟩ := typed_return v.typed found e
    have forms := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp body).1).1
    simp only [Option.any_eq_true] at forms
    obtain ⟨ty, result, bits⟩ := forms
    have typ : b.typeOf (temp t) = some ty := by
      simp [Body.typeOf, Body.typeId, Body.rootType, temp, ret, result]
    exact ⟨_, rfl, .returned result (valid _ _ typ bits out.memory.reg)
      (v.clean ran found ok e) valid sizes⟩
  | trap => exact ⟨_, rfl, .trapped⟩
  | raise =>
    have empty := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp body).1).2
    obtain ⟨_, _, _, issued, _⟩ := typed_raise v.typed found e
    simp [empty] at issued
  | unreachable => simp [e, Body.termOK] at term

/-- Progress and preservation for one dynamic branch decision. The proof
rejects invalid booleans and uses the actual chosen edge. -/
theorem step_safe (v : Verified b) (body : b.scalarBody = true)
    (live : Safe b initial (.live i f)) :
    ∃ next, step b i f = some next ∧ Safe b initial next := by
  cases live with
  | live ran valid sizes =>
    obtain ⟨block, s, found, checked⟩ := v.progress ran
    obtain ⟨seq, available⟩ := Option.filter_eq_some_iff.mp checked
    have inFragment := List.all_eq_true.mp (Bool.and_eq_true_iff.mp body).2
      block (List.mem_of_getElem? found)
    have result := instructions_safe (typed_block v.typed found).1
      (List.all_eq_true.mp inFragment) valid seq
    rcases result with ⟨reason, trap⟩ | ⟨out, ranOps, tags, good, len⟩
    · exact ⟨.trapped reason, by simp [step, found, trap], .trapped⟩
    · subst s
      simpa [step, found, ranOps, available] using
        dispatch_safe v body ran found checked good (len.trans sizes)

/-- No finite execution can get stuck. If it returns, the value fits the
declared result and ownership has been restored. -/
theorem run_safe (v : Verified b) (body : b.scalarBody = true)
    (n : Nat) {st : State} (safe : Safe b initial st) :
    ∃ out, run b n st = some out ∧ Safe b initial out := by
  induction n generalizing st with
  | zero => exact ⟨st, rfl, safe⟩
  | succ n ih =>
    cases st with
    | returned | trapped => exact ⟨_, rfl, safe⟩
    | live i f =>
      obtain ⟨next, did, more⟩ := step_safe v body safe
      simpa [run, did] using ih more

theorem sound (v : Verified b) (body : b.scalarBody = true)
    (valid : initial.Typed b) (n : Nat) :
    ∃ out, run b n (start b initial) = some out ∧ Safe b initial out :=
  run_safe v body n (.live .entry valid rfl)

end Blood.Compiler.Machine
