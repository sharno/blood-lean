import Blood.Compiler.Infer.Trail.Step

namespace Blood.Compiler.Infer

theorem Journal.pop_length {j j' : Journal} (ok : j.pop = some j') :
    j.undo.length = j'.undo.length + 1 := by
  obtain ⟨r, _ | ⟨e, log⟩⟩ := j
  · contradiction
  · simp [Journal.pop, Option.bind_eq_some_iff] at ok
    obtain ⟨_, _, rfl⟩ := ok
    rfl

namespace Program
open Prove.Source.Typed.Control (Stmt Routine Exit repeatWhile resume thenDo)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The loop reads the current table on each visit. -/
def test (args : Table × Mark × Unit) : Option Bool :=
  (more.eval meaning args).map id

theorem test_eq (t : Table) (m : Mark) :
    test (t, m, ()) = some (decide (t.undo.length > m.trail)) := by
  rw [test, more_exact]
  rfl

/-- The guard implies that the physical undo vector has a last entry. -/
theorem active_step (lib : Close) (fuel : Nat) (marks : List Nat) (m : Mark)
    (j : Journal) (has : j.undo.length > m.trail) :
    undoStep.run (runtime lib) fuel (⟨j, marks⟩, m, ()) = j.pop.map (restored marks m) := by
  obtain ⟨r, _ | ⟨e, log⟩⟩ := j
  · simp at has
  · exact step_exact ..

/-- An adequate budget gives exactly the undo suffix, including the
case of no writes since a checkpoint. No rank or index is assumed valid. -/
theorem loop_exact (lib : Close) (fuel : Nat) (marks : List Nat) (m : Mark)
    (budget : Nat) (j : Journal) (enough : j.undo.length - m.trail ≤ budget) :
    repeatWhile test (undoStep.run (runtime lib) fuel) budget (⟨j, marks⟩, m, ()) =
      (j.rewind (j.undo.length - m.trail)).map (restored marks m) := by
  induction budget generalizing j with
  | zero =>
    have no : ¬j.undo.length > m.trail := by omega
    rw [repeatWhile, test_eq, show j.undo.length - m.trail = 0 by omega]
    simp [no, Journal.rewind, restored]
  | succ n ih =>
    rw [repeatWhile, test_eq]
    by_cases has : j.undo.length > m.trail
    · simp only [has, decide_true, Option.bind_eq_bind, Option.bind_some, ite_true,
        active_step lib fuel marks m j has]
      rw [show j.undo.length - m.trail = j.undo.length - m.trail - 1 + 1 by omega, Journal.rewind]
      cases pop : j.pop with
      | none => rfl
      | some j' =>
        have len := Journal.pop_length pop
        rw [show j.undo.length - m.trail - 1 = j'.undo.length - m.trail by omega]
        exact ih j' (by omega)
    · rw [show j.undo.length - m.trail = 0 by omega]
      simp [has, Journal.rewind, restored]

/-- Too few iterations cannot be mistaken for a successful rollback. -/
theorem short_loop (lib : Close) (fuel : Nat) (marks : List Nat) (m : Mark)
    (budget : Nat) (j : Journal) (short : budget < j.undo.length - m.trail) :
    repeatWhile test (undoStep.run (runtime lib) fuel) budget (⟨j, marks⟩, m, ()) = none := by
  induction budget generalizing j with
  | zero =>
    rw [repeatWhile, test_eq]
    simp [show j.undo.length > m.trail by omega]
  | succ n ih =>
    rw [repeatWhile, test_eq]
    have has : j.undo.length > m.trail := by omega
    simp only [has, decide_true, Option.bind_eq_bind, Option.bind_some, ite_true,
      active_step lib fuel marks m j has]
    cases pop : j.pop with
    | none => rfl
    | some j' =>
      have len := Journal.pop_length pop
      exact ih j' (by omega)

theorem rollback_exact {lib : Close} (linked : ∀ t, lib t = some t.close)
    (t : Table) (m : Mark) (n : Nat) (enough : t.undo.length - m.trail ≤ n) :
    rollback.exec (runtime lib) n (t, m, ()) = (t.rollback m).map (fun post => (post, m, ())) := by
  have loop : (Stmt.whileLoop (A := actions) (r := none) more undoStep).run
      (runtime lib) n (t, m, ()) =
      (t.toJournal.rewind (t.undo.length - m.trail)).map (restored t.marks m) :=
    loop_exact lib n t.marks m n t.toJournal enough
  unfold Routine.exec Table.rollback
  dsimp only [rollback]
  rw [Stmt.run, loop]
  cases result : t.toJournal.rewind (t.undo.length - m.trail) with
  | none => rfl
  | some j =>
    simp [thenDo, restored, Stmt.run, runtime, act, dest, Prove.Source.resolve,
      Prove.Source.Ref.get, Prove.Source.Ref.set, linked]

end Program
end Blood.Compiler.Infer
