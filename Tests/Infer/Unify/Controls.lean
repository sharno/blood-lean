import Tests.Infer.Unify.Linked
import Tests.Infer.Fixtures

namespace Blood.Compiler.Infer.Tests
open Unify Fixtures

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- Remove a rollback without damaging the syntax. Equality with the
typed program must fail, even when the altered arm is never reached. -/
private def omitted := Surface.Tests.excerpt unifyText 1 7 ++
  "\n        UnifyErr.Cycle { var, ty } => { fail UnifyErr.Cycle { var, ty } }\n" ++
  Surface.Tests.excerpt unifyText 9 11

example : (Surface.parse omitted).isSome = true ∧
    Surface.parse omitted ≠ some (Source.code.declare .pub "InferTable.unify" Source.passing) := by
  decide +kernel

/-- One alias merge writes both a rank and a link. Inject each possible
result after those writes to exercise the wrapper independently of go. -/
private def mergeThen (answer : Except UnifyErr Unit) : Go := fun s cache _ =>
  let a := (s.arena.unionVars ⟨0⟩ ⟨1⟩).2
  some ⟨answer, ⟨a, s.scratch.start 3 ⟨2⟩⟩, cache⟩

private def request : Goal := ⟨bindAlias.nodes, fun _ => none, ⟨1⟩, ⟨2⟩, .exact⟩

/-- The fixture already has an open mark at offset zero. The child's
second mark has the same offset but only one of the two may be closed. -/
example : unify (mergeThen (.ok ())) bindAlias.before request =
    some (.ok (), ⟨bindAlias.after.arena, bindAlias.before.scratch.start 3 ⟨2⟩⟩) ∧
    bindAlias.after.arena.table.undo.length = 2 := by
  rw [unify_run]
  exact ⟨rfl, rfl⟩

example (e : UnifyErr) : unify (mergeThen (.error e)) bindAlias.before request =
    some (.error e, ⟨bindAlias.before.arena, bindAlias.before.scratch.start 3 ⟨2⟩⟩) := by
  rw [unify_run]
  rfl

/-- An unsupported execution is propagated, never caught as a mismatch. -/
example : unify (fun _ _ _ => none) bindAlias.before request = none := by
  rw [unify_run]
  rfl

end Blood.Compiler.Infer.Tests
