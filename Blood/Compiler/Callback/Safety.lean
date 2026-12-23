import Blood.Compiler.Callback.Env

/-! The owner lives throughout the sequence of synchronous calls. Only a
scalar result or a trap can leave the sequence. The budget cuts execution at
a real machine state and places no restriction on the number of loop visits. -/
namespace Blood.Compiler.Callback

/-- Verification of a decoded sequence in its caller's environment. -/
structure Verified (program : List Procedure) (owner : Procedure) where
  /-- Data recovered from the three graphs. -/
  plan : Plan
  /-- The actual instructions and dependency slots select this plan. -/
  found : decode program owner = some plan
  /-- All captured scalars and the argument are wired to the inner graph. -/
  wires : plan.wired owner.outer.body = true
  /-- The literal has a checked graph invariant. -/
  literal : Compiler.Verified plan.body
  /-- The literal manipulates only the supported scalar payloads. -/
  scalar : plan.body.scalarBody = true

/-- Parse and check both the link and the callback's graph invariant. -/
def verify (program : List Procedure) (owner : Procedure) (fuel : Nat) :
    Option (Verified program owner) := do
  if h : (decode program owner).isSome then
    let p := (decode program owner).get h
    if connected : p.wired owner.outer.body then
      let v ← Compiler.verify p.body fuel
      if scalar : p.body.scalarBody then
        return ⟨p, (Option.some_get h).symm, connected, v, scalar⟩
      else none
    else none
  else none

/-- An active callback, a final scalar, or a terminal trap. -/
inductive State where
  /-- A running frame and the number of applications still to be started. -/
  | active (remaining pc : Nat) (frame : Machine.Frame)
  /-- All applications have completed. -/
  | returned (value : Nat)
  /-- Evaluation stopped at an explicit or checked operation. -/
  | trapped (reason : Trap)

/-- Start an invocation, rereading captures from the original owner. -/
def beginCall (p : Plan) (m : Memory) (remaining value : Nat) : State :=
  .active remaining p.body.entry ⟨p.body.start id, p.frame m value⟩

/-- A callback result becomes either the next scalar argument or the
overall result. No local frame crosses that boundary. -/
def resume (p : Plan) (m : Memory) (remaining : Nat) : Machine.State → State
  | .live pc f => .active remaining pc f
  | .trapped t => .trapped t
  | .returned n _ =>
    match remaining with
    | 0 => .returned n
    | k + 1 => beginCall p m k n

/-- One step of an active sequence. -/
def step (p : Plan) (m : Memory) (remaining pc : Nat) (f : Machine.Frame) : Option State :=
  (Machine.step p.body pc f).map (resume p m remaining)

/-- A budget of zero preserves the current state, including any pending calls. -/
def run (p : Plan) (m : Memory) : Nat → State → Option State
  | 0, st => some st
  | n + 1, .active r i f => (step p m r i f).bind (run p m n)
  | _ + 1, st@(.returned _) | _ + 1, st@(.trapped _) => some st

/-- Interpret the exported program without using proof objects. -/
def execute (program : List Procedure) (owner : Procedure) (m : Memory) (n : Nat) :
    Option State := do
  let p ← decode program owner
  run p m n (beginCall p m p.remaining (localValue m p.first))

/-- An execution carries the live owner and the exact frame prepared for
its current argument. Completed states contain no callback environment. -/
inductive Safe (p : Plan) (m : Memory) : State → Prop where
  /-- The currently executing literal has an initialized, typed frame. -/
  | active {n r pc f} : r ≤ p.remaining → (Ty.int false 64).fits n →
      Machine.Safe p.body (p.frame m n) (.live pc f) → Safe p m (.active r pc f)
  /-- The result has a valid `u64` representation. -/
  | returned {n} : (Ty.int false 64).fits n → Safe p m (.returned n)
  /-- A trap stops the chain immediately. -/
  | trapped {reason} : Safe p m (.trapped reason)

variable {program : List Procedure} {owner : Procedure} (v : Verified program owner)
  {m : Memory} {r i : Nat} {f : Machine.Frame} {st : State}

theorem Verified.start (ok : m.Typed owner.outer.body) (count : r ≤ v.plan.remaining)
    {arg : Nat} (value : (Ty.int false 64).fits arg) :
    Safe v.plan m (beginCall v.plan m r arg) :=
  .active count value (.live .entry (frame_typed ok v.wires value) rfl)

theorem Verified.progress (ok : m.Typed owner.outer.body) (safe : Safe v.plan m (.active r i f)) :
    ∃ out, step v.plan m r i f = some out ∧ Safe v.plan m out := by
  cases safe with
  | @active arg _ _ _ count fits frame =>
    obtain ⟨next, ran, valid⟩ := Machine.step_safe v.literal v.scalar frame
    refine ⟨_, by rw [step, ran]; rfl, ?_⟩
    cases valid with
    | live arrived typed len => exact .active count fits (.live arrived typed len)
    | trapped => exact .trapped
    | returned result valid _ _ _ =>
      have wire := v.wires
      simp only [Plan.wired, Bool.and_eq_true, beq_iff_eq] at wire
      cases result.symm.trans wire.1.1.2
      cases r with
      | zero => exact .returned valid
      | succ k => exact v.start ok (Nat.le_of_succ_le count) valid

theorem Verified.preservation (ok : m.Typed owner.outer.body) (n : Nat)
    (safe : Safe v.plan m st) :
    ∃ out, run v.plan m n st = some out ∧ Safe v.plan m out := by
  induction n generalizing st with
  | zero => exact ⟨_, rfl, safe⟩
  | succ n ih =>
    cases st with
    | returned | trapped => exact ⟨_, rfl, safe⟩
    | active r i f =>
      obtain ⟨_, did, next⟩ := v.progress ok safe
      simpa [run, did] using ih next

/-- Every finite observation of the actual linked program is live,
trapped, or returns a well-typed scalar. -/
theorem Verified.sound (ok : m.Typed owner.outer.body) (n : Nat) :
    ∃ out, execute program owner m n = some out ∧ Safe v.plan m out := by
  simp only [execute, v.found, Option.bind_eq_bind, Option.bind_some]
  exact v.preservation ok n (v.start ok (Nat.le_refl _) (first_value ok v.wires))

include v in
/-- On completion no captured local or reference is returned, and the
result can be represented in 64 bits. -/
theorem Verified.result (ok : m.Typed owner.outer.body) {n value : Nat}
    (returned : execute program owner m n = some (.returned value)) : value < 2^64 := by
  obtain ⟨_, ran, safe⟩ := v.sound ok n
  cases ran.symm.trans returned
  cases safe with
  | returned valid => exact valid

end Blood.Compiler.Callback
