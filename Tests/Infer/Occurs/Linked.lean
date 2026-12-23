import Tests.Infer.Occurs.Source
import Tests.Infer.Resolve
import Tests.Types.Children
import Blood.Compiler.Infer.Occurs.Source.Execute
import Blood.Compiler.Infer.Occurs.Path

namespace Blood.Compiler.Infer.Tests
open Prove.Source.Typed.Control (Routine)
open Occurs (State fuel edges)
open Occurs.Source (Room)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Every procedure import checks the erasure of a separate declaration. -/
abbrev searchLibrary : Occurs.Source.Library := ⟨find, resolve, Types.Tests.access.child⟩

theorem search_implements : Occurs.Source.Implements searchLibrary :=
  ⟨find_eq, resolve_eq, Types.Tests.access_exact⟩

/-- Interpret the parsed declaration on a mutable arena and reusable scratch. -/
def occurs (s : State) (nodes : List Ty) (v : Var) (t : TypeId) : Option (Bool × State) :=
  (Occurs.Source.occurs.checkedMut occursText (Occurs.Source.runtime searchLibrary)
    (fuel nodes) (s, nodes, v, t, ())).map fun (out, post, _) => (out, post)

variable {nodes : List Ty} {s : State} {v : Var}

theorem occurs_eq (valid : Ready nodes s.arena) (room : Room nodes s.arena)
    (ok : s.scratch.Valid) (inside : v.index < s.arena.table.rows.slots.length) (t : TypeId) :
    occurs s nodes v t = s.occurs nodes v t := by
  rw [occurs, Routine.checkedMut_eq (fn := Occurs.Source.occurs) occurs_source,
    Occurs.Source.execute search_implements valid room ok inside]
  cases s.occurs nodes v t <;> rfl

/-- The result is true exactly when a finite path from the input leads
to an unbound member of the queried class. The post-state is ready for
another search, even with sharing, cycles or invalid child ids. -/
theorem occurs_correct (valid : Ready nodes s.arena) (room : Room nodes s.arena)
    (ok : s.scratch.Valid) (inside : v.index < s.arena.table.rows.slots.length) (t : TypeId) :
    ∃ result post, occurs s nodes v t = some (result, post) ∧
      (result = true ↔ Mentions nodes s.arena (s.arena.lookup v).1 t) ∧
      Equivalent s.arena post.arena ∧ Ready nodes post.arena ∧ post.scratch.Valid ∧
      Room nodes post.arena ∧ post.scratch.work.length ≤ max s.scratch.work.length (1 + edges nodes) := by
  obtain ⟨result, post, ran, ans, short⟩ := Occurs.correct valid ok inside t
  exact ⟨result, post, (occurs_eq valid room ok inside t).trans ran,
    ans.iff_contains.trans (Occurs.Graph.contains_iff valid), ans.same, valid.equivalent ans.same,
    ans.valid, room.after ans.same, short⟩

/-- The scratch fields are independent of rollback. While a mark is
active all transactional columns and both stacks stay byte-for-byte equal. -/
theorem occurs_marked (valid : Ready nodes s.arena) (room : Room nodes s.arena)
    (ok : s.scratch.Valid) (inside : v.index < s.arena.table.rows.slots.length)
    (active : s.arena.table.marks ≠ []) (t : TypeId) :
    ∃ result scratch, occurs s nodes v t = some (result, ⟨s.arena, scratch⟩) ∧
      (result = true ↔ Mentions nodes s.arena (s.arena.lookup v).1 t) ∧ scratch.Valid := by
  obtain ⟨result, ⟨a, scratch⟩, ran, iff_path, same, _, reusable, _⟩ := occurs_correct valid room ok inside t
  have eq : a = s.arena := same.marked active
  exact ⟨result, scratch, eq ▸ ran, iff_path, reusable⟩

end Blood.Compiler.Infer.Tests
