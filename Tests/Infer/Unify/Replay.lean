import Tests.Infer.Unify.Sequence

namespace Blood.Compiler.Infer.Tests.Checked
open Occurs (State)
open Unify
open Fixtures

/-- The uniform bound and the smaller budget used in the fixture
give identical answers whenever both computations finish. -/
theorem call_native {x : Unify.Sample} (member : x ∈ equations) :
    call x.before x.goal = some x.expected := by
  obtain ⟨ok, room, clean, mark⟩ := sample_conditions member
  obtain ⟨out, ran, _⟩ := available (g := x.goal) ⟨ok, room, clean, mark⟩
  have replay := (native member).1
  unfold call at ran ⊢
  rw [execute_eq ok room clean mark] at ran replay ⊢
  let k := max (budget x.nodes) 16
  have first : Unify.transaction (solve k) x.before x.goal = some out :=
    Refines.wrapper (stable (Nat.le_max_left ..)) ran
  have second : Unify.transaction (solve k) x.before x.goal = some x.expected :=
    Refines.wrapper (stable (Nat.le_max_right ..)) replay
  exact ran.trans (first.symm.trans second)

private def question (x : Unify.Sample) : Equation := ⟨x.goal.pair, x.rel⟩

private theorem replay (x : Unify.Sample) (member : x ∈ equations) (es : List Equation) :
    Unify.sequence call x.nodes (fun _ => none) (question x :: es) x.before =
      (Unify.sequence call x.nodes (fun _ => none) es x.after).map fun (reports, post) =>
        ((question x, x.expected.1) :: reports, post) := by
  have step : call x.before ((question x).goal x.nodes (fun _ => none)) = some x.expected :=
    call_native member
  rw [Unify.sequence, step]
  simp only [Option.bind_eq_bind, Option.bind_some, Unify.Sample.expected]
  cases Unify.sequence call x.nodes (fun _ => none) es x.after <;> rfl

/-- All seven comparisons between the native mark and rollback. -/
def trace : List Equation :=
  [lateCycle, lateMismatch, lateView, commitMerge, rejectOccurs, commitBind, sameHead].map question

/-- The exact reports in their original order. -/
def answers : List Report :=
  [(question lateCycle, .error (.cycle ⟨0⟩ ⟨5⟩)),
    (question lateMismatch, .error (.mismatch ⟨3⟩ ⟨4⟩)),
    (question lateView, .error (.viewMismatch ⟨6⟩ ⟨4⟩)),
    (question commitMerge, .ok ()), (question rejectOccurs, .error (.cycle ⟨0⟩ ⟨5⟩)),
    (question commitBind, .ok ()), (question sameHead, .ok ())]

theorem chain : Unify.sequence call lateCycle.nodes (fun _ => none) trace lateCycle.before =
    some (answers, sameHead.after) := by
  simp only [trace, List.map_cons, List.map_nil]
  rw [replay lateCycle (by decide +kernel)]
  erw [replay lateMismatch (by decide +kernel), replay lateView (by decide +kernel),
    replay commitMerge (by decide +kernel), replay rejectOccurs (by decide +kernel), replay commitBind (by decide +kernel),
    replay sameHead (by decide +kernel)]
  rfl

/-- The outer rollback bridges these seven projections and the next
native input without resetting the occurrence search's scratch. -/
def before : State := replace lateCycle.before { lateCycle.before.arena.table with marks := [] }

theorem restore_native :
    speculate lateCycle.nodes (fun _ => none) trace before =
      some (answers, sameHead.after, afterRollback.before) := by
  rw [speculate, mark_eq _ (by decide +kernel)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  erw [chain]
  simp only [Option.bind_some]
  rw [rollback_eq _ _ _ (by decide +kernel)]
  rfl

/-- Execute the next exact binding on the actual restored state. -/
theorem continue_native :
    (do
      let (_, _, restored) ← speculate lateCycle.nodes (fun _ => none) trace before
      call restored afterRollback.goal) = some afterRollback.expected := by
  rw [restore_native, Option.bind_eq_bind, Option.bind_some]
  exact call_native (x := afterRollback) (by decide +kernel)

end Blood.Compiler.Infer.Tests.Checked
