import Tests.Infer.Unify.Linked
import Tests.Infer.Fixtures

namespace Blood.Compiler.Infer.Tests
open Occurs (State)
open Unify

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

variable {s post : State} {g : Goal} {e : UnifyErr} {depth : Nat}

/-- Every completed rejection restores the entire input arena, for
any depth bound. Only the scratch fields can escape the transaction. -/
theorem recursive_failure (clean : s.arena.table.Clean) (room : s.arena.table.marks.length + 1 < 2^64)
    (ran : unify (solve depth) s g = some (.error e, post)) :
    post.arena = s.arena ∧ ∃ out, solve depth (enter s) .fresh g = some out ∧
      out.answer = .error e ∧ post.scratch = out.state.scratch :=
  unify_failure clean room (journaled depth s g) ran

theorem recursive_commit (clean : s.arena.table.Clean) (room : s.arena.table.marks.length + 1 < 2^64)
    (ran : unify (solve depth) s g = some (.ok (), post)) :
    Table.Changes s.arena.table post.arena.table ∧
    post.arena.tys = s.arena.tys ∧ post.arena.origins = s.arena.origins := by
  rw [unify_eq clean room (journaled depth s g)] at ran
  exact committed clean (journaled depth s g) ran

/-- The check is independent of the wrapper implementation. Link it
to the parsed wrapper via the transaction proof. -/
theorem replay_unification (x : Unify.Sample) (ok : x.agrees depth = true) :
    unify (solve depth) x.before x.goal = some x.expected ∧ Solver.Valid x.nodes x.before := by
  simp only [Unify.Sample.agrees, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_iff, decide_eq_true_eq, certify_iff, Option.any_eq_true] at ok
  obtain ⟨⟨⟨valid, clean⟩, room⟩, ⟨answer, after⟩, ran, same, state⟩ := ok
  have neat : x.before.arena.table.Clean := by
    intro empty
    simpa [empty] using clean
  rw [unify_eq neat room (journaled depth x.before x.goal), ran]
  refine ⟨?_, valid⟩
  rw [Unify.Sample.expected, ← same, ← state]
  cases answer <;> rfl

open Fixtures in
theorem equations_checked : equations.all (Unify.Sample.agrees 16) = true := by decide +kernel

theorem native_unification {x : Unify.Sample} (member : x ∈ Fixtures.equations) :
    unify (solve 16) x.before x.goal = some x.expected :=
  (replay_unification x (List.all_eq_true.mp equations_checked x member)).1

open Fixtures in
theorem unification_coverage : equations.length = 23 ∧ (equations.filter (·.failure.isSome)).length = 11 ∧
    lateCycle.failure = some (.cycle ⟨0⟩ ⟨5⟩) ∧ lateMismatch.failure = some (.mismatch ⟨3⟩ ⟨4⟩) ∧
    lateView.failure = some (.viewMismatch ⟨6⟩ ⟨4⟩) ∧ lateCycle.before.arena = lateCycle.after.arena ∧
    lateCycle.before.scratch ≠ lateCycle.after.scratch ∧ commitMerge.after.arena.table.undo.length = 2 ∧
    commitBind.after.arena.table.undo.length = 3 ∧ afterRollback.before.arena.table.undo = [] := by
  decide +kernel

open Fixtures in
/-- A single borrow preserves the inner view. Matching two views retains
the read policy, and probing a mismatch leaves inference state untouched. -/
theorem borrow_coverage :
    borrowInner.failure = none ∧ borrowInner.after.arena.table.rows.slots = [.bound ⟨4⟩] ∧
    peelLeft.failure = some (.viewMismatch ⟨4⟩ ⟨2⟩) ∧ peelRight.failure = none ∧
    nestedBottom.failure = none ∧ diagnosticRead.failure = some (.viewMismatch ⟨8⟩ ⟨10⟩) ∧
    diagnosticRead.after = diagnosticRead.before := by decide +kernel

end Blood.Compiler.Infer.Tests
