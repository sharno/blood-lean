import Blood.Compiler.Own.Vacancies.Model

namespace Blood.Compiler.Own.Vacancies

variable {xs ys : List Row} {k : Key} {v : Row} {s : Slot}

/-- Reaching a block again may repeat the same key with a weaker flag. -/
def Unique (xs : List Row) : Prop := (xs.map Row.key).Nodup

theorem key_mem : contains xs k = true ↔ k ∈ xs.map Row.key := by
  rw [contains_iff, List.mem_map]

theorem insert_keys (xs : List Row) (v : Row) (k : Key) :
    contains (insert xs v) k = (contains xs k || v.key == k) := by
  unfold insert
  split
  · rename_i h
    by_cases eq : v.key = k
    · simp [← eq, h]
    · simp [eq]
  · simp [contains]

theorem merge_keys (xs ys : List Row) (k : Key) :
    contains (merge xs ys) k = (contains xs k || contains ys k) := by
  induction ys generalizing xs with
  | nil => simp [merge, contains]
  | cons v vs ih =>
    change contains (merge (insert xs v) vs) k = _
    rw [ih, insert_keys, Bool.or_assoc]
    rfl

theorem merge_prefix (xs ys : List Row) : xs <+: merge xs ys := by
  induction ys generalizing xs with
  | nil => exact List.prefix_refl _
  | cons v vs ih =>
    refine List.IsPrefix.trans (l₂ := insert xs v) ?_ (ih _)
    unfold insert
    split
    · exact List.prefix_refl _
    · exact List.prefix_append _ _

theorem merge_mem (h : v ∈ merge xs ys) : v ∈ xs ∨ v ∈ ys := by
  induction ys generalizing xs with
  | nil => exact .inl h
  | cons a l ih =>
    change v ∈ merge (insert xs a) l at h
    rcases ih h with mem | mem
    · unfold insert at mem
      split at mem
      · exact .inl mem
      · simp only [List.mem_append, List.mem_singleton] at mem
        exact mem.imp_right (fun e => List.mem_cons.mpr (.inl e))
    · exact .inr (List.mem_cons_of_mem _ mem)

theorem insert_unique (ok : Unique xs) (row : Row) : Unique (insert xs row) := by
  unfold insert
  split
  · exact ok
  · rename_i miss
    rw [key_mem] at miss
    simp [Unique, List.nodup_append] at *
    exact ⟨ok, miss⟩

theorem merge_unique (ok : Unique xs) (ys : List Row) : Unique (merge xs ys) := by
  induction ys generalizing xs with
  | nil => exact ok
  | cons v vs ih => exact ih (insert_unique ok v)

theorem merge_append (ok : Unique (xs ++ ys)) : merge xs ys = xs ++ ys := by
  induction ys generalizing xs with
  | nil => simp [merge]
  | cons v vs ih =>
    have miss : ¬ contains xs v.key = true := by
      rw [key_mem]
      have apart := (List.nodup_append.mp (by simpa [Unique] using ok :
        (xs.map Row.key ++ (v :: vs).map Row.key).Nodup)).2.2
      intro found
      exact apart v.key found v.key (by simp) rfl
    change merge (insert xs v) vs = _
    rw [insert, ite_eq_right miss, ih (by simpa using ok)]
    simp

theorem first_exact (unique : Unique xs) : Entry.unseen.add xs = xs := by
  change merge [] xs = xs
  rw [merge_append (by simpa using unique), List.nil_append]

theorem present_key : present xs s = true ↔
    ∃ key, contains xs key = true ∧ key.slot = s := by
  constructor
  · intro h
    obtain ⟨v, hv, eq⟩ := present_iff.mp h
    exact ⟨v.key, contains_iff.mpr ⟨v, hv, rfl⟩, eq⟩
  · rintro ⟨key, hit, rfl⟩
    exact contains_present hit

theorem join_keys (xs ys : List Row) (k : Key) :
    contains (join xs ys) k = (contains xs k || contains ys k) := by
  unfold join
  rw [merge_keys]
  simp [contains, List.any_map, weaken, Function.comp_def]

theorem join_present (xs ys : List Row) (s : Slot) :
    present (join xs ys) s = (present xs s || present ys s) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true]
  simp only [present_key, join_keys, Bool.or_eq_true, or_and_right, exists_or]

theorem join_unique (ok : Unique xs) (ys : List Row) : Unique (join xs ys) := by
  apply merge_unique
  simpa [Unique, List.map_map, Function.comp_def, weaken] using ok

end Blood.Compiler.Own.Vacancies
