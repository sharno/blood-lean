import Tests.Infer.Unify.Transaction

namespace Blood.Compiler.Infer.Tests.Read
open Unify

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private def s := Fixtures.sameHead.before

private theorem marked : s.arena.table.marks ≠ [] := by decide +kernel

/-- Neither in-progress cyclic pair may be treated as a solved pair. -/
example : same s [.slice 0, .slice 1] (fun _ => none) ⟨0⟩ ⟨1⟩ = some (false, s) := by
  rw [same_eq marked (by decide +kernel)]
  decide +kernel

/-- A read may look through an outer view on each visit. -/
example : same s [.tuple [2], .tuple [3], .view 3, .bool] (fun _ => none) ⟨0⟩ ⟨1⟩ =
    some (true, s) := by
  rw [same_eq marked (by decide +kernel)]
  decide +kernel

/-- Function signatures fall through to raw node equality in this revision.
Two distinct result IDs are enough to produce a negative diagnostic test. -/
example : same s [.fn [] 2, .fn [] 3, .bool, .bool] (fun _ => none) ⟨0⟩ ⟨1⟩ =
    some (false, s) := by
  rw [same_eq marked (by decide +kernel)]
  decide +kernel

/-- Equal IDs succeed before indexing but after the depth check. -/
example :
    same s [.unit] (fun _ => none) ⟨3⟩ ⟨3⟩ = some (true, s) ∧
    same s [.unit] (fun _ => none) ⟨3⟩ ⟨4⟩ = some (false, s) ∧
    same s [] (fun _ => none) ⟨3⟩ ⟨3⟩ = some (false, s) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [same_eq marked (by decide +kernel)] <;> decide +kernel

/-- With arities unequal no element is read, even with an unavailable child. -/
example (sig : Signatures) (m : Memo) (n : Nat) :
    vectorWith (base (recurse 0)) s [] sig m [8] [] n = some (false, s, m) ∧
    vectorWith (base (recurse 0)) s [] sig m [] [] n = some (true, s, m) ∧
    vectorWith (base (recurse 0)) s [] sig m [8] [9] n = none := by
  rw [vector_eq]
  exact ⟨rfl, rfl, rfl⟩

end Blood.Compiler.Infer.Tests.Read
