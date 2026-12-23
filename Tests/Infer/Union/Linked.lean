import Tests.Infer.Union.Source
import Tests.Infer.Find
import Tests.Infer.Trail
import Blood.Compiler.Infer.Union.Execute

namespace Blood.Compiler.Infer.Tests
open Surface.Tests (excerpt)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- All three dependencies execute their own parsed declarations. -/
abbrev helpers : Rule.Library := ⟨find, join, setSlot⟩

theorem implements : Rule.Implements helpers := ⟨find_eq, join_eq, set_eq⟩

/-- Execute the entire parsed union and retain errors and post-state. -/
def unionVars (a : Arena) (x y : Var) : Option Attempt :=
  (Rule.unionCode.checked .pub "InferTable.union_vars" Rule.passing (excerpt unionText 14 46)
    (Rule.runtime helpers) 0 (a, x, y, ())).map fun (out, b, _) => (out, b)

variable {nodes : List Ty} {a b : Arena} {x y l r : Var} {kl kr : Constraint}

theorem union_eq (room : Rule.Space a)
    (safe : Rule.Safe ((a.lookup x).2.lookup y).2 (a.lookup x).1 ((a.lookup x).2.lookup y).1) :
    unionVars a x y = some (a.unionVars x y) := by
  unfold unionVars Fallible.checked
  rw [ite_eq_left union_source, Rule.execute implements x y room safe]
  rfl

/-- No precondition on literal widths, rank order, sharing, history of
compression, or depth of either argument in the forest. -/
theorem union_correct (valid : Ready nodes a) (ranks : Ranked a) (room : Rule.Space a)
    (left : Free a x l kl) (right : Free a y r kr) :
    ∃ out, unionVars a x y = some out ∧ UnionSpec nodes a l r kl kr out ∧ a.Edits out.2 2 := by
  obtain ⟨_, o, p, hp⟩ := left
  obtain ⟨_, s, q, hq⟩ := right
  exact ⟨_, union_eq room (Rule.safe_lookups valid ranks p.valid q.valid),
    Arena.union_correct valid ranks ⟨_, o, p, hp⟩ ⟨_, s, q, hq⟩,
    a.union_edits x y⟩

/-- Absence of any common literal family is both necessary and sufficient
for failure. An open mark makes this a zero-write failure. -/
theorem mismatch_iff (valid : Ready nodes a) (ranks : Ranked a) (room : Rule.Space a)
    (left : Free a x l kl) (right : Free a y r kr) (active : a.table.marks ≠ []) :
    unionVars a x y = some (.error (.mismatch (a.name l) (a.name r)), a) ↔
      ¬ ∃ f, kl.allows f ∧ kr.allows f := by
  obtain ⟨⟨result, post⟩, run, spec, _⟩ := union_correct valid ranks room left right
  rw [run]
  cases result with
  | error err =>
    obtain ⟨rfl, same, no⟩ := spec
    rw [same.marked active]
    exact iff_of_true rfl no
  | ok u =>
    change Merged nodes a post l r kl kr at spec
    obtain ⟨_, k, _, _, which, _⟩ := spec.result
    have common : ∃ f, kl.allows f ∧ kr.allows f := by
      rcases which with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact (Constraint.compatible kl kr).mp ⟨k, h⟩
      · obtain ⟨f, a, b⟩ := (Constraint.compatible kr kl).mp ⟨k, h⟩
        exact ⟨f, b, a⟩
    simp [common]

/-- From parsed mark through parsed union and parsed rollback, even for
a rank increase paired with a slot change. -/
theorem union_rollback {t : Table} {m : Mark} (clean : t.Clean)
    (markRoom : t.marks.length + 1 < 2^64) (opened : mark t = some (m, a.table))
    {result : Except UnifyErr Unit} (room : Rule.Space a)
    (safe : Rule.Safe ((a.lookup x).2.lookup y).2 (a.lookup x).1 ((a.lookup x).2.lookup y).1)
    (ran : unionVars a x y = some (result, b)) :
    rollback b.table m (b.table.undo.length - m.trail) = some t ∧
    b.tys = a.tys ∧ b.origins = a.origins := by
  have changes := a.union_edits x y
  have matched : b = (a.unionVars x y).2 := by
    rw [union_eq room safe] at ran
    exact (Prod.mk.inj (Option.some.inj ran)).2.symm
  subst b
  exact ⟨(transaction clean markRoom opened changes.changes).1, changes.tys, changes.origins⟩

end Blood.Compiler.Infer.Tests
