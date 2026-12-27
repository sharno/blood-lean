import Blood.Compiler.Ownership.Primitives
import Blood.Compiler.Cleanup.Safety

/-! The same store, mask stack and consumption history support a
standalone graph or a caller linked to a real destructor. The step
relation does not use change claims, origin claims or a schedule. -/
namespace Blood.Compiler.Ownership
open Cleanup (State Action Event Schedule Sends step)

variable {b : Body} {s t u : State} {p q : Place} {v : Cell Place}
  {a : Action} {op : Op} {ops : List Op} {blk : Block} {pc i j dst src : Nat}
  {program : List ResourceProc} {d : ResourceProc} {call : Call}

/-- No placeholder destructor is needed to check a standalone body. -/
inductive Subject where
  /-- A body without consuming calls. -/
  | plain (body : Body)
  /-- A body with a shared nominal table and callable consumers. -/
  | linked (program : List ResourceProc) (proc : ResourceProc)

/-- The graph whose storage and effects we track. -/
def Subject.body : Subject → Body
  | .plain b => b
  | .linked _ proc => proc.decl.body

/-- The untyped action of a standalone operation. A BIR destructor
consumes its argument. Its register types are checked separately. -/
def standalone (op : Op) : Action :=
  match op with
  | .intrinsic dst .releaseText args =>
    match args with
    | [.temp src] => .consume dst src
    | [] | [.site _] | _ :: _ :: _ => .ordinary op
  | .read .. | .fill .. | .scopeEnd _ | .pure .. | .call .. | .make .. | .enter _ |
    .leave _ | .bind .. | .closure .. | .invoke .. | .intrinsic _ .len _ |
    .intrinsic _ .slice _ | .intrinsic _ .lend _ | .intrinsic _ .borrow _ |
    .intrinsic _ .regionSlice _ | .intrinsic _ .unwindBegin _ | .intrinsic _ .unwindEnd _ =>
    .ordinary op

/-- The only nonordinary operation here is the built-in text destructor. -/
def primitiveOK (b : Body) : Action → Bool
  | .ordinary op => b.opOK op
  | .consume dst src => b.typeOf (temp dst) == some .unit && b.typeOf (temp src) == some .text
  | .push _ | .pop .. => false

/-- Calls and unwind intrinsics use the existing resolved destructor
semantics. The ordinary machine handles shared loans, including the
text primitives executed before or after cleanup. -/
def decode (subject : Subject) (op : Op) : Option Action :=
  let ordinary := if subject.body.opOK op then some (.ordinary op) else none
  match subject with
  | .plain b => (some (standalone op)).filter (primitiveOK b)
  | .linked library caller =>
    match op with
    | .intrinsic _ .len _ | .intrinsic _ .slice _ | .intrinsic _ .lend _ => ordinary
    | .read .. | .fill .. | .scopeEnd _ | .pure .. | .call .. | .make .. | .enter _ |
      .leave _ | .bind .. | .closure .. | .invoke .. | .intrinsic _ .borrow _ |
      .intrinsic _ .regionSlice _ | .intrinsic _ .unwindBegin _ | .intrinsic _ .unwindEnd _ |
      .intrinsic _ .releaseText _ =>
      Cleanup.decode library caller op

/-- One entry state, including every retained argument. -/
def beginState (subject : Subject) : State := ⟨subject.body.start id, [], []⟩

/-- The only precondition in addition to successful ordinary execution
is the direct-lender check. The other actions only produce scalar bits. -/
def permit (s : State) : Action → Bool
  | .ordinary instruction => admissible s.store instruction
  | .push _ | .pop .. | .consume .. => true

/-- One actual transition and its certificate-checking refinement. -/
abbrev Transition := State → Op → Option State

/-- Run the decoded instruction on real owner identities. -/
def advance (x : Subject) : Transition := fun s op => (decode x op).bind (step · s)

/-- Reject an indirect lender even if the underlying storage operation
would succeed. Acceptance never changes the next state. -/
def examine (x : Subject) : Transition := fun s op =>
  ((decode x op).filter (permit s)).bind (step · s)

/-- Check the terminator's operand after the entire instruction stream. -/
def finishBlock (x : Subject) (next : Transition) (blk : Block) (s : State) : Option State :=
  (blk.ops.foldlM next s).filter fun t => x.body.termOK blk.term && available blk.term t.store

/-- Actual control flow uses the original, unguarded primitive steps. -/
abbrev At (x : Subject) := Arrives x.body (finishBlock x (advance x)) (beginState x)

variable {x : Subject}

theorem examined (ok : examine x s op = some t) :
    ∃ action, decode x op = some action ∧ permit s action = true ∧ step action s = some t := by
  obtain ⟨action, allowed, ran⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨_, (Option.filter_eq_some_iff.mp allowed).1, (Option.filter_eq_some_iff.mp allowed).2, ran⟩

theorem executes (ok : examine x s op = some t) : advance x s op = some t := by
  obtain ⟨_, decoded, _, ran⟩ := examined ok
  exact Option.bind_eq_some_iff.mpr ⟨_, decoded, ran⟩

theorem executes_all (ok : ops.foldlM (examine x) s = some t) :
    ops.foldlM (advance x) s = some t := by
  induction ops generalizing s with
  | nil => exact ok
  | cons op ops ih =>
    rw [List.foldlM_cons] at ok ⊢
    obtain ⟨_, did, rest⟩ := Option.bind_eq_some_iff.mp ok
    exact Option.bind_eq_some_iff.mpr ⟨_, executes did, ih rest⟩

theorem executes_block (ok : finishBlock x (examine x) blk s = some t) :
    finishBlock x (advance x) blk s = some t := by
  obtain ⟨ran, tested⟩ := Option.filter_eq_some_iff.mp ok
  exact Option.filter_eq_some_iff.mpr ⟨executes_all ran, tested⟩

theorem step_safe (safe : Safe b s.store) (allowed : permit s a = true)
    (ran : step a s = some t) : Safe b t.store := by
  cases a with
  | ordinary op =>
    obtain ⟨st, moved, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact safe.execute allowed moved
  | push reg =>
    simp only [step] at ran
    split at ran <;> try contradiction
    obtain ⟨_, put, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact safe.put .bits put
  | pop dst reg =>
    simp only [step] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    obtain ⟨⟨cell, rest⟩, took, more⟩ := Option.bind_eq_some_iff.mp ran
    cases cell <;> try contradiction
    obtain ⟨_, put, result⟩ := Option.bind_eq_some_iff.mp more
    cases result
    exact (safe.take took).1.put .bits put
  | consume dst src =>
    obtain ⟨⟨cell, rest⟩, took, more⟩ := Option.bind_eq_some_iff.mp ran
    cases cell <;> try contradiction
    obtain ⟨_, put, result⟩ := Option.bind_eq_some_iff.mp more
    cases result
    exact (safe.take took).1.put .bits put

private theorem cleanup_ordinary {actual : Op}
    (decoded : Cleanup.decode program d op = some (.ordinary actual)) : actual = op := by
  simp only [Cleanup.decode] at decoded
  split at decoded <;> repeat' first | contradiction | split at decoded | cases decoded | rfl

theorem ordinary_eq {actual : Op} (decoded : decode x op = some (.ordinary actual)) :
    actual = op := by
  cases x with
  | plain =>
    simp only [decode] at decoded
    have obs := Option.some.inj (Option.filter_eq_some_iff.mp decoded).1
    simp only [standalone] at obs
    split at obs <;> repeat' first | contradiction | split at obs | cases obs | rfl
  | linked program d =>
    simp only [decode] at decoded
    split at decoded
    all_goals first
      | exact cleanup_ordinary decoded
      | split at decoded <;> cases decoded
        rfl

theorem call_resolved (decoded : decode (.linked program d) (.call dst call) = some a) :
    ∃ src, call.args = [.temp src] ∧ Cleanup.consumes program d dst call src = true ∧
      a = .consume dst src := by
  simp only [decode, Cleanup.decode] at decoded
  split at decoded <;> try contradiction
  rename_i src args
  split at decoded <;> try contradiction
  rename_i allowed
  cases decoded
  exact ⟨src, args, allowed, rfl⟩

end Blood.Compiler.Ownership
