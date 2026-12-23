import Tests.Own.Checked
import Blood.Compiler.Own.Euler.Checked

namespace Blood.Compiler.Own.Tests
open Blood.Surface.Tests Euler

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- All lines of the mutable traversal, from signature through closing brace. -/
def traversal := excerpt source 68 98

theorem traversal_source : Surface.parse traversal = some program.erase := by decide +kernel

/-- The actual procedure call, with all three source bodies linked. -/
def runQueries (input : Tree) (a b : Id) :=
  (Euler.run traversal input).bind fun out => compare out.rows a b

theorem source_queries {d : Table} {f : Forest} {a b : Id} {x y : Cell}
    (ok : Valid d f) (prior : Id → Stamp) (left : d[a.index]? = some x)
    (right : d[b.index]? = some y) :
    runQueries ⟨d, f.roots, prior⟩ a b =
      some (decide (x.addr.Covers y.addr), x.addr.alias y.addr) := by
  rw [← final_queries ok prior left right, ← implements traversal_source ok, Option.bind_map]
  rfl

/-- The original contents of the timestamp columns are irrelevant for
every physical entry. No claim is needed about unallocated indices. -/
theorem fresh {d : Table} {f : Forest} (ok : Valid d f) (prior : Id → Stamp) :
    (Euler.run traversal ⟨d, f.roots, prior⟩).map Tree.rows = finish d f.roots Export.blank := by
  rw [implements traversal_source ok, ok.completes, ok.completes]
  apply congrArg some
  apply List.ext_getElem?
  intro i
  simp only [materialize, List.getElem?_mapIdx]
  cases row : d[i]? with
  | none => rfl
  | some cell =>
    obtain ⟨v, h, id⟩ := ok.visit (List.getElem?_eq_some_iff.mp row).choose
    have same := (Forest.walk_exact ok.nodup ⟨1, prior⟩ h).trans
      (Forest.walk_exact ok.nodup ⟨1, Export.blank⟩ h).symm
    rw [id] at same
    simp [same]

/-- Every compiler timestamp, for arbitrary stale marks, comes out of
the parsed Blood procedure. Every pair of lookups has the exact result. -/
theorem all_tables {e : Export} (mem : e ∈ Fixtures.tables) (prior : Id → Stamp) :
    ∃ out, (Euler.run traversal ⟨e.cells, e.roots, prior⟩).map Tree.rows = some out ∧
      out.map Row.stamp = e.times ∧
      ∀ {a b : Id} {x y : Cell}, e.cells[a.index]? = some x → e.cells[b.index]? = some y →
        compare out a b = some (decide (x.addr.Covers y.addr), x.addr.alias y.addr) := by
  obtain ⟨f, order, ok⟩ := (checked mem).layout
  have run : (Euler.run traversal ⟨e.cells, e.roots, prior⟩).map Tree.rows = e.replay := by
    unfold Export.replay
    rw [← order]
    exact fresh ok prior
  rw [run]
  exact all_pairs mem

/-- An altered write cannot reuse the original statement certificate. -/
example : Surface.parse
    "priv fn own_path_finish_euler(mut tree: OwnPathTree) { tree.paths[0].tin = 1 }" ≠
      some program.erase := by decide +kernel

private def single : Tree :=
  ⟨[⟨⟨.local 0, []⟩, []⟩], [⟨0⟩], Export.blank⟩

private def trial (n : Nat) (t : Tree) : Option (List Stamp) :=
  (program.body.run semantics n (t, ())).map fun result => result.2.1.rows.map Row.stamp

-- Failures are observable independently of the well-formedness theorem.
example : trial 0 single = none := by decide +kernel
example : trial 1 single = some [⟨1, 2⟩] := by decide +kernel
example : trial 1 {single with roots := [⟨1⟩]} = none := by decide +kernel
example : (step.run semantics 1 (0, ⟨0⟩, [], [⟨0⟩], 2, single, ())).isSome = false := by
  decide +kernel
example :
    (step.run semantics 1 (0, ⟨0⟩, [0], [⟨0⟩], 2^32 - 1, single, ())).isSome = false := by
  decide +kernel

end Blood.Compiler.Own.Tests
