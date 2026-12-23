import Tests.Infer.ResolveSource
import Blood.Compiler.Infer.Resolve.Execute
import Blood.Compiler.Infer.Resolve.Fixed

namespace Blood.Compiler.Infer.Tests
open Surface.Tests (excerpt)
open Prove.Source.Typed.Control (Routine)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- Invoke the parsed resolver with the parsed find as its only procedure
import. The projection keeps both the id and the changes to the table. -/
def resolve (a : Arena) (nodes : List Ty) (id : TypeId) : Option (TypeId × Arena) :=
  (Program.resolveCode.checkedMut (excerpt lookup 49 72) (Program.linkedRuntime find)
    (nodes.length + a.table.rows.slots.length + 1) (a, nodes, id, ())).map
    fun (out, post, _) => (out, post)

theorem resolve_eq (a : Arena) (nodes : List Ty) (id : TypeId)
    (room : nodes.length + a.table.rows.slots.length < 2^64) :
    resolve a nodes id = some (a.resolve nodes id) := by
  rw [resolve, Routine.checkedMut_eq (fn := Program.resolveCode) resolve_source,
    Program.resolve_exact find_eq nodes a id _ room (Nat.lt_succ_self _)]
  rfl

/-- The source interpreters produce a canonical head and a second call
returns that head with the identical post-state. -/
theorem canonical {nodes : List Ty} {a : Arena} {id : TypeId} (valid : Ready nodes a)
    (hit : id.index < nodes.length) (room : nodes.length + a.table.rows.slots.length < 2^64) :
    ∃ out post, resolve a nodes id = some (out, post) ∧ Resolves nodes a id out ∧
      Equivalent a post ∧ Ready nodes post ∧ resolve post nodes out = some (out, post) ∧
      ∀ x, Resolves nodes a id x → out = x := by
  obtain ⟨head, same, post, fixed⟩ := valid.idempotent hit
  refine ⟨_, _, resolve_eq a nodes id room, head, same, post, ?_, fun _ h => head.unique valid h⟩
  rw [resolve_eq _ _ _ (by rw [same.count]; exact room), fixed]

/-- Even cyclic bindings, out-of-range links and short catalogs cannot
modify a marked table. -/
theorem resolve_marked {a : Arena} {nodes : List Ty}
    (room : nodes.length + a.table.rows.slots.length < 2^64)
    (openMark : a.table.marks ≠ []) (id : TypeId) :
    ∃ result, resolve a nodes id = some (result, a) := by
  have keep : (a.resolve nodes id).2 = a :=
    (Arena.walk_preserves nodes _ a id).marked openMark
  rw [resolve_eq _ _ _ room]
  exact ⟨(a.resolve nodes id).1, congrArg some (Prod.ext rfl keep)⟩

private def sample (s : Slot) (names : List TypeId) : Arena :=
  ⟨⟨⟨⟨[.link ⟨1⟩, .link ⟨2⟩, s], [0, 1, 2]⟩, []⟩, []⟩, names,
    [⟨8, 1⟩, ⟨9, 2⟩, ⟨10, 3⟩]⟩

private def nodes : List Ty := [.unit, .infer 0, .infer 1, .infer 2, .view 1]
private def names : List TypeId := [⟨1⟩, ⟨2⟩, ⟨3⟩]

example : (resolve (sample (.unbound ⟨10, 3⟩ .general) names) nodes ⟨1⟩).map Prod.fst =
    some ⟨3⟩ := by rw [resolve_eq _ _ _ (by decide)]; decide +kernel

example : (resolve (sample (.bound ⟨4⟩) names) nodes ⟨1⟩).map Prod.fst = some ⟨4⟩ := by
  rw [resolve_eq _ _ _ (by decide)]
  decide +kernel

example : (resolve (sample (.bound ⟨4⟩) []) nodes ⟨1⟩).map Prod.fst = some ⟨1⟩ := by
  rw [resolve_eq _ _ _ (by decide)]
  decide +kernel

/-- A malformed self-binding does not require an unbounded walk. -/
example : (resolve (sample (.bound ⟨3⟩) names) nodes ⟨1⟩).map Prod.fst = some ⟨3⟩ := by
  rw [resolve_eq _ _ _ (by decide)]
  decide +kernel

end Blood.Compiler.Infer.Tests
