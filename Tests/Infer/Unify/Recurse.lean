import Blood.Compiler.Infer.Unify.Step.Model
import Tests.Infer.Unify.Step
import Tests.Infer.Unify.Correct

namespace Blood.Compiler.Infer.Tests
open Unify
open Occurs (State)
open Prove.Source.Typed.Control (Fallible)

/-- Check the entire private declaration before executing any branch. -/
def checkedStep (lib : Step.Library) : Go := fun s m g =>
  (Step.code.checked .priv "infer_unify_go" Step.passing unifyGoText (Step.runtime lib) 0
    (Step.env s m g)).map fun (answer, post) => ⟨answer, post.1, post.2.2.2.1⟩

theorem checkedStep_eq (lib : Step.Library) : checkedStep lib = Step.execute lib := by
  funext s m g
  unfold checkedStep Fallible.checked
  rw [ite_eq_left unify_go_source, Step.execute_eq]

/-- Every recursive call uses the checked procedure. The parameter
supplies its imports given the checked procedure one level down. -/
def recurse (link : Go → Step.Library) : Nat → Go
  | 0 => fun _ _ _ => none
  | n+1 => checkedStep (link (recurse link n))

theorem recurse_eq (n : Nat) : recurse Step.imports n = solve n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [recurse, ih, checkedStep_eq]
    funext s m g
    exact Step.step_eq _ _ _ _

variable {s : State} {g : Goal} {depth : Nat} {out : Response}

/-- The parsed wrapper and parsed private recursion jointly inherit
the depth bound and postcondition for these imports. -/
theorem checked_unify_total (ok : Sound g.nodes s) (clean : s.arena.table.Clean)
    (room : s.arena.table.marks.length + 1 < 2^64) (enough : budget g.nodes ≤ depth) :
    ∃ answer, unify (recurse Step.imports depth) s g = some answer ∧ Outcome s g answer := by
  rw [recurse_eq]
  exact unify_total ok clean room enough

theorem checked_unify_correct (ok : Sound g.nodes s) (clean : s.arena.table.Clean)
    (room : s.arena.table.marks.length + 1 < 2^64)
    (ran : unify (recurse Step.imports depth) s g = some out) : Outcome s g out := by
  rw [recurse_eq] at ran
  exact unify_correct ok clean room ran

/-- Failure restores even malformed inputs, without acyclicity. -/
theorem checked_unify_rollback {e : UnifyErr} {post : State} (clean : s.arena.table.Clean)
    (room : s.arena.table.marks.length + 1 < 2^64)
    (ran : unify (recurse Step.imports depth) s g = some (.error e, post)) :
    post.arena = s.arena := by
  rw [recurse_eq] at ran
  exact (recursive_failure clean room ran).1

theorem checked_native {x : Unify.Sample} (member : x ∈ Fixtures.equations) :
    unify (recurse Step.imports 16) x.before x.goal = some x.expected ∧
    Outcome x.before x.goal x.expected := by
  rw [recurse_eq]
  exact ⟨native_unification member, native_outcome member⟩

end Blood.Compiler.Infer.Tests
