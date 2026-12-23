import Tests.Infer.FindSource
import Blood.Compiler.Infer.Find.Execute
import Blood.Compiler.Infer.Find.Preservation

namespace Blood.Compiler.Infer.Tests
open Surface.Tests (excerpt)
open Prove.Source.Typed.Control (Routine)
open Program (localRuntime)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- Execute the checked lookup with one final guard test after the
row-count limit. Return its answer and all mutated table fields. -/
def find (t : Table) (v : Var) : Option (Var × Table) :=
  (Program.find.checkedMut (excerpt lookup 8 38) localRuntime
    (t.rows.slots.length + 1) (t, v, ())).map fun (root, post, _) => (root, post)

theorem find_eq (t : Table) (v : Var) : find t v = some (t.find v) := by
  rw [find, Routine.checkedMut_eq (fn := Program.find) find_source,
    Program.find_exact t v _ (Nat.lt_succ_self _)]
  rfl

theorem original (a : Arena) (v : Var) :
    Program.originOf.checked (excerpt lookup 41 43) localRuntime 0 (a, v, ()) = a.origins[v.index]? ∧
    Program.tyOf.checked (excerpt lookup 1 1) localRuntime 0 (a, v, ()) = a.tys[v.index]? := by
  rw [Routine.checked_eq (fn := Program.tyOf) ty_source,
    Routine.checked_eq (fn := Program.originOf) origin_source]
  exact ⟨Program.origin_exact .., Program.ty_exact ..⟩

/-- This result also applies to malformed inputs, where the returned
variable need not be an in-range representative. -/
theorem marked (t : Table) (v : Var) (openMark : t.marks ≠ []) :
    find t v = some (climb t.rows.slots t.rows.slots.length v, t) := by
  rw [find_eq, Table.find_marked openMark]

/-- The parsed two-pass lookup preserves all equivalence classes, ranks
and transaction state and redirects exactly the selected chain when closed. -/
theorem compression {t : Table} {v : Var} (valid : Forest t.rows.slots)
    (inBounds : v.index < t.rows.slots.length) :
    ∃ path root post, Chain t.rows.slots v path root ∧ find t v = some (root, post) ∧
      Forest post.rows.slots ∧ Table.Changes t post ∧ post.rows.ranks = t.rows.ranks ∧
      post.undo = t.undo ∧ post.marks = t.marks ∧
      (∀ u : Var, post.rows.slots[u.index]? =
        if t.marks.isEmpty && decide (u ∈ path) then some (.link root) else t.rows.slots[u.index]?) ∧
      (∀ u : Var, u.index < t.rows.slots.length →
        (find post u).map Prod.fst = (find t u).map Prod.fst) := by
  obtain ⟨path, root, reaches⟩ := valid v inBounds
  obtain ⟨_, ranks, undo, marks⟩ := t.find_shape v
  refine ⟨path, root, (t.find v).2, reaches, ?_, valid.preserved inBounds, t.find_changes v,
    ranks, undo, marks, Table.changed reaches, ?_⟩
  · rw [find_eq, ← Table.lookup reaches]
  · intro u hu
    rw [find_eq, find_eq, Option.map_some, Option.map_some, valid.same_roots inBounds hu]

/-- A shared suffix and a bound representative, with no rank assumption. -/
private def chain : Table :=
  ⟨⟨⟨[.link ⟨1⟩, .link ⟨2⟩, .link ⟨3⟩, .bound ⟨8⟩, .link ⟨1⟩], [0, 0, 0, 0, 0]⟩, []⟩, []⟩

example : (find chain ⟨0⟩).map (fun (r, t) => (r, t.rows.slots)) = some
    (⟨3⟩, [.link ⟨3⟩, .link ⟨3⟩, .link ⟨3⟩, .bound ⟨8⟩, .link ⟨1⟩]) := by
  rw [find_eq]
  decide +kernel

example : find chain.beginTx ⟨0⟩ = some (⟨3⟩, chain.beginTx) := by rw [find_eq]; decide +kernel

/-- The hop bound stops a full cycle and a dangling link without
asserting that either one names a legitimate representative. -/
private def malformed : Table := ⟨⟨⟨[.link ⟨1⟩, .link ⟨0⟩, .link ⟨7⟩], []⟩, []⟩, []⟩

example : (find malformed ⟨0⟩).map Prod.fst = some ⟨1⟩ ∧
    (find malformed ⟨2⟩).map Prod.fst = some ⟨7⟩ ∧
    (find malformed ⟨11⟩).map Prod.fst = some ⟨11⟩ := by
  simp only [find_eq]
  decide +kernel

end Blood.Compiler.Infer.Tests
