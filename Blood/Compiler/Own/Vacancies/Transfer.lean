import Blood.Compiler.Own.Vacancies.Progress

namespace Blood.Compiler.Own.Vacancies

variable {xs : List Row} {s t : Slot} {k : Key}

theorem take_keys (xs : List Row) (k a : Key) :
    contains (take xs k) a =
      (contains xs a || !k.slot.indices.isEmpty && k == a) := by
  unfold take
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp [insert_keys, h]

theorem take_present (xs : List Row) (k : Key) (s : Slot) :
    present (take xs k) s =
      (present xs s || !k.slot.indices.isEmpty && k.slot == s) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true]
  simp only [present_key, take_keys, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    or_and_right, exists_or]
  grind

/-- A second take may not erase an earlier uncertain witness. -/
theorem take_uncertain (xs : List Row) (k : Key) (s : Slot) :
    uncertain (take xs k) s = uncertain xs s := by
  unfold take insert
  split
  · rfl
  · split
    · rfl
    · by_cases eq : k.slot = s
      · simp [uncertain, eq]
      · simp [uncertain, eq]

theorem take_definite (xs : List Row) (k : Key) (s : Slot) :
    definite (take xs k) s =
      (definite xs s || (!k.slot.indices.isEmpty && k.slot == s && !uncertain xs s)) := by
  simp only [definite, take_present, take_uncertain]
  cases uncertain xs s <;> simp

theorem take_unique (ok : Unique xs) (k : Key) : Unique (take xs k) := by
  unfold take
  split
  · exact ok
  · exact insert_unique ok _

theorem Uniform.take_valid (ok : Uniform xs) (k : Key) : Uniform (take xs k) := by
  intro v hv
  rw [take_definite]
  unfold take insert at hv
  by_cases old : v ∈ xs
  · have presentV : present xs v.key.slot = true := present_iff.mpr ⟨v, old, rfl⟩
    rw [ok v old]
    simp [definite, presentV, Bool.and_comm]
    exact Or.inr
  · split at hv
    · contradiction
    · split at hv
      · contradiction
      · rename_i indexed _
        simp [old] at hv
        subst v
        simp [definite, indexed]
        exact Or.inr

/-- Record removal is independent of the returned Boolean. -/
theorem refill_mem {v : Row} : v ∈ (refill xs s).2 ↔
    v ∈ xs ∧ (s.indices = [] ∨ v.key.slot ≠ s) := by
  unfold refill
  by_cases h : s.indices = [] <;> simp [h]

theorem refill_unique (ok : Unique xs) (s : Slot) : Unique (refill xs s).2 := by
  unfold refill
  split
  · exact ok
  · exact (List.filter_sublist.map Row.key).nodup ok

theorem refill_keys (xs : List Row) (s : Slot) (k : Key) :
    contains (refill xs s).2 k =
      (contains xs k && (s.indices.isEmpty || k.slot != s)) := by
  rw [Bool.eq_iff_iff]
  simp only [contains_iff, refill_mem, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff,
    bne_iff_ne]
  grind

theorem refill_definite (xs : List Row) (s t : Slot) :
    definite (refill xs s).2 t =
      (definite xs t && (s.indices.isEmpty || t != s)) := by
  rw [Bool.eq_iff_iff]
  simp only [definite_iff, refill_mem, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff,
    bne_iff_ne]
  grind

theorem Uniform.refill_valid (ok : Uniform xs) (s : Slot) : Uniform (refill xs s).2 := by
  intro v hv
  obtain ⟨mem, h⟩ := refill_mem.mp hv
  rw [refill_definite, ok v mem]
  rcases h with h | h <;> simp [h]

theorem refill_true : (refill xs s).1 = true ↔ s.indices ≠ [] ∧ definite xs s = true := by
  unfold refill
  by_cases h : s.indices = [] <;> simp [h]

theorem refill_twice (xs : List Row) (s : Slot) :
    refill (refill xs s).2 s = (false, (refill xs s).2) := by
  unfold refill
  by_cases h : s.indices = []
  · simp [h]
  · have no : definite (refill xs s).2 s = false := by simp [refill_definite, h]
    simp [refill, h] at no
    simp [h, no, List.filter_filter]

theorem single_refill (indexed : k.slot.indices ≠ []) :
    refill (take [] k) s = (true, []) ↔ s = k.slot := by
  by_cases eq : s = k.slot
  · simp [eq, refill, take, insert, contains, indexed, definite, present, uncertain]
  · have no : (refill (take [] k) s).1 ≠ true := by
      rw [ne_eq, refill_true, take_definite]
      simp [Ne.symm eq, definite, present]
    exact iff_of_false (fun h => no (congrArg Prod.fst h)) eq

end Blood.Compiler.Own.Vacancies
