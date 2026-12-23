import Tests.Infer.Union.Fixtures
import Tests.Infer.Union.Linked

namespace Blood.Compiler.Infer.Tests
open Fixtures (unions)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem verified : unions.all Sample.agrees = true := by decide +kernel

/-- A finite rank check can justify replay even before establishing
that a particular input has a history of well-formed operations. -/
theorem checked_safe (a : Arena) (x y : Var)
    (small : ∀ k ∈ a.table.rows.ranks, k.toNat + 1 < 2^8) :
    Rule.Safe ((a.lookup x).2.lookup y).2 (a.lookup x).1 ((a.lookup x).2.lookup y).1 := by
  intro _ l r left right
  have same := (a.lookup_preserves x).trans ((a.lookup x).2.lookup_preserves y)
  have low := (Rows.read_iff.mp left).2
  have high := (Rows.read_iff.mp right).2
  rw [same.ranks] at low high
  unfold Rule.CanBump Pairing.order
  intro _
  split
  · exact small _ (List.mem_of_getElem? high)
  · exact small _ (List.mem_of_getElem? low)

/-- The parsed implementation agrees on success or the complete error
and all projected post-state fields, including both nested stacks. -/
theorem sample_exact (s : Sample) (h : s.agrees = true) :
    unionVars s.before s.x s.y = some s.expected := by
  simp only [Sample.agrees, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨small, room⟩, outcome⟩, post⟩ := h
  rw [union_eq (fun _ => room) (checked_safe s.before s.x s.y small), Sample.expected,
    ← outcome, ← post]
  generalize s.before.unionVars s.x s.y = result
  obtain ⟨status, after⟩ := result
  cases status <;> rfl

theorem native_union {s : Sample} (member : s ∈ unions) :
    unionVars s.before s.x s.y = some s.expected :=
  sample_exact s (List.all_eq_true.mp verified s member)

theorem coverage : unions.length = 12 ∧ (unions.filter (·.failure.isSome)).length = 3 ∧
    (unions.filter (fun s => !s.before.table.marks.isEmpty)).length = 7 := by decide +kernel

/-- Each rollback matches the subsequent *independently read* table.
The inner checkpoint is taken after the two outer unions. -/
theorem nested_replay :
    let inner := Fixtures.higherRight.after.table
    let outer := Fixtures.tieGeneral.before.table
    mark inner = some (inner.mark, Fixtures.bothFloats.before.table) ∧
    rollback Fixtures.sameClass.after.table inner.mark 4 = some Fixtures.restored.before.table ∧
    mark outer = some (outer.mark, Fixtures.tieNarrow.before.table) ∧
    rollback Fixtures.restored.after.table outer.mark 3 = some outer := by
  dsimp only
  rw [mark_eq _ (by decide), mark_eq _ (by decide), rollback_eq _ _ _ (by decide),
    rollback_eq _ _ _ (by decide)]
  decide +kernel

/-- Changing a single expected rank or diagnostic must invalidate a trace. -/
example : ({ Fixtures.tieNarrow with
      after.table.rows.ranks := Fixtures.tieNarrow.after.table.rows.ranks.set 0 0 }).agrees = false ∧
    ({ Fixtures.conflict with failure := none }).agrees = false := by decide +kernel

end Blood.Compiler.Infer.Tests
