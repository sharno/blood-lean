import Blood.Compiler.Own.Forest

namespace Blood.Compiler.Own
open Overlap (Key aliases)

namespace Forest

variable {f : Forest} {t : Nat} {a b : Visit}

/-- An enter time alone determines its visit. -/
theorem unique_enter (ha : a ∈ f.number t) (hb : b ∈ f.number t)
    (same : a.stamp.enter = b.stamp.enter) : a = b := by
  induction f generalizing t with
  | nil => cases ha
  | cons n sub rest ih il =>
    simp only [number, List.mem_cons, List.mem_append] at ha hb
    rcases ha with rfl | inner | later <;> rcases hb with rfl | inner' | later'
    · rfl
    · have := bounds inner'
      simp only at same
      omega
    · have := bounds later'
      simp only at same
      omega
    · have := bounds inner
      simp only at same
      omega
    · exact ih inner inner'
    · have := bounds inner
      have := bounds later'
      omega
    · have := bounds later
      simp only at same
      omega
    · have := bounds later
      have := bounds inner'
      omega
    · exact il later later'

/-- Constant-time containment is equivalent to prefix at the shared
root. The nine cases distinguish the root, its descendants, and all
later trees. Each comparison between the latter two is strictly disjoint. -/
theorem exact_intervals (shape : f.shaped = true) (ha : a ∈ f.number t) (hb : b ∈ f.number t) :
    a.stamp.Contains b.stamp ↔ a.node.addr.Covers b.node.addr := by
  induction f generalizing t with
  | nil => cases ha
  | cons n sub rest ih il =>
    obtain ⟨subOk, restOk, down, disjoint⟩ := shaped_cons.mp shape
    simp only [number, List.mem_cons, List.mem_append] at ha hb
    rcases ha with rfl | inner | later <;> rcases hb with rfl | inner' | later'
    · exact iff_of_true ⟨Nat.le_refl _, Nat.le_refl _⟩ (.refl _)
    · have := bounds inner'
      exact iff_of_true (by unfold Stamp.Contains; simp only; omega) (down _ (visited inner')).1
    · have := bounds later'
      exact iff_of_false (by unfold Stamp.Contains; simp only; omega)
        (disjoint _ (visited later')).1
    · have := bounds inner
      exact iff_of_false (by unfold Stamp.Contains; simp only; omega) (down _ (visited inner)).2
    · exact ih subOk inner inner'
    · have := bounds inner
      have := bounds later'
      have apart := (disjoint _ (visited later')).descend (down _ (visited inner)).1
      exact iff_of_false (by unfold Stamp.Contains; omega) apart.1
    · have := bounds later
      exact iff_of_false (by unfold Stamp.Contains; simp only; omega)
        (disjoint _ (visited later)).2
    · have := bounds later
      have := bounds inner'
      have apart := (disjoint _ (visited later)).descend (down _ (visited inner')).1
      exact iff_of_false (by unfold Stamp.Contains; omega) apart.2
    · exact il restOk later later'

/-- Distinct visits necessarily have distinct addresses. -/
theorem unique_address (shape : f.shaped = true) (ha : a ∈ f.number t) (hb : b ∈ f.number t)
    (same : a.node.addr = b.node.addr) : a = b := by
  have ab := (exact_intervals shape ha hb).mpr (by rw [same]; exact .refl _)
  have ba := (exact_intervals shape hb ha).mpr (by rw [same]; exact .refl _)
  exact unique_enter ha hb (Nat.le_antisymm ab.1 ba.1)

/-- Independent of how many branches are in the trie, a fast shortcut
can never disagree with the result of reading both projection chains. -/
theorem overlap (shape : f.shaped = true) (ha : a ∈ f.number t) (hb : b ∈ f.number t) :
    a.row.overlaps b.row = a.node.addr.alias b.node.addr :=
  Row.overlaps_eq (exact_intervals shape ha hb).mp (exact_intervals shape hb ha).mp

end Forest

end Blood.Compiler.Own
