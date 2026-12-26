import Tests.Infer.Unify.Source
import Tests.Infer.Trail
import Blood.Compiler.Infer.Unify.Execute

namespace Blood.Compiler.Infer.Tests
open Unify
open Occurs (State)
open Prove.Source.Typed.Control (Fallible)

/-- Supply just enough loop fuel to rewind the actual suffix. -/
def checks (go : Go) : Source.Library where
  mark := mark
  close := close
  rollback := fun t m => rollback t m (t.undo.length - m.trail)
  go := go

/-- Execute the checked public wrapper, including each parsed checkpoint operation. -/
def unify (go : Go) (s : State) (g : Goal) : Option Response :=
  (Source.code.checked .pub "InferTable.unify" Source.passing unifyText (Source.runtime (checks go))
    0 (Source.env s g)).map fun (answer, after, _) => (answer, after)

/-- No assumption on the behavior of the recursive solver. -/
theorem unify_run (go : Go) (s : State) (g : Goal) :
    unify go s g = Source.run (checks go) s g := by
  unfold unify Fallible.checked
  rw [ite_eq_left unify_source, Source.execute]
  cases Source.run (checks go) s g <;> rfl

variable {s post : State} {go : Go} {g : Goal} {out : Result} {e : UnifyErr}

theorem unify_id (equal : g.left = g.right) (go : Go) (s : State) :
    unify go s g = some (.ok (), s) := by
  simp [unify_run, Source.run, equal]

private theorem finish_eq (clean : s.arena.table.Clean) (go : Go)
    {n : Nat} (changes : Arena.Edits (enter s).arena out.state.arena n) :
    Source.finish (checks go) s.arena.table.mark out = some (settle s out) := by
  cases answer : out.answer with
  | ok u => simp [Source.finish, settle, answer, checks, close_eq]
  | error err =>
    have undo := changes.changes.rollback clean
    have names : out.state.arena.tys = s.arena.tys := changes.tys
    have sites : out.state.arena.origins = s.arena.origins := changes.origins
    simp [Source.finish, settle, answer, checks, rollback_eq _ _ _ (Nat.le_refl _), undo,
      replace, names, sites]

/-- For a journaled call this is the precise observable state on all
three diagnostic paths as well as success and interpreter exhaustion. -/
theorem unify_eq (clean : s.arena.table.Clean) (room : s.arena.table.marks.length + 1 < 2^64)
    (logged : Journaled go s g) : unify go s g = Unify.transaction go s g := by
  rw [unify_run, Source.run, Unify.transaction]
  by_cases eq : g.left = g.right
  · simp [eq]
  simp only [eq, ↓reduceIte, checks, mark_eq _ room, Option.bind_eq_bind, Option.bind_some]
  change ((go (enter s) .fresh g).bind (Source.finish (checks go) s.arena.table.mark)) = _
  cases h : go (enter s) .fresh g with
  | none => rfl
  | some value =>
    obtain ⟨_, edits⟩ := logged h
    exact finish_eq clean go edits

theorem unify_failure (clean : s.arena.table.Clean) (room : s.arena.table.marks.length + 1 < 2^64)
    (logged : Journaled go s g) (ran : unify go s g = some (.error e, post)) :
    post.arena = s.arena ∧ ∃ out, go (enter s) .fresh g = some out ∧
      out.answer = .error e ∧ post.scratch = out.state.scratch := by
  rw [unify_eq clean room logged] at ran
  exact failure ran

/-- An already open mark can still undo every effect of the child,
including when both marks store the same numeric trail offset. -/
theorem unify_nested {outer : Table} (clean : outer.Clean)
    (prior : Table.Changes outer.beginTx s.arena.table)
    (room : s.arena.table.marks.length + 1 < 2^64) (logged : Journaled go s g)
    {answer : Except UnifyErr Unit} (ran : unify go s g = some (answer, post)) :
    rollback post.arena.table outer.mark (post.arena.table.undo.length - outer.mark.trail) =
      some outer := by
  rw [unify_eq (prior.clean outer.clean_begin) room logged] at ran
  rw [rollback_eq _ _ _ (Nat.le_refl _)]
  cases answer with
  | ok _ => exact (prior.trans (committed (prior.clean outer.clean_begin) logged ran).1).rollback clean
  | error err =>
    rw [(failure ran).1]
    exact prior.rollback clean

end Blood.Compiler.Infer.Tests
