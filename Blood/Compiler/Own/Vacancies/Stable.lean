import Blood.Compiler.Own.Vacancies.Definite

namespace Blood.Compiler.Own.Vacancies

/-- All witnesses at a slot have the same certainty bit. -/
def Uniform (xs : List Row) : Prop :=
  ∀ v ∈ xs, v.maybe = !definite xs v.key.slot

/-- At a fixed point the old vector covers the incoming keys and the
incoming path respects every existing must fact. -/
structure Covers (xs ys : List Row) : Prop where
  /-- No new take witnesses. -/
  keys : ∀ k, contains ys k = true → contains xs k = true
  /-- Every definite slot remains definite. -/
  slots : ∀ s, definite xs s = true → definite ys s = true

variable {xs ys zs : List Row} {s : Slot}

theorem Uniform.join_left (ok : Uniform xs) (ys : List Row) : Uniform (join xs ys) := by
  intro v hv
  rw [join_definite]
  rcases merge_mem hv with old | new
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp old
    simp [weaken, ok u hu]
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp new
    change (u.maybe || !definite (xs.map (weaken ys)) u.key.slot) =
      !(definite xs u.key.slot && definite ys u.key.slot)
    rw [marked_definite]
    by_cases h : definite ys u.key.slot = true
    · rw [(definite_iff.mp h).2 u hu rfl]
      simp
    · simp [h]

theorem Covers.refl (xs : List Row) : Covers xs xs := ⟨fun _ => id, fun _ => id⟩

theorem Covers.trans (left : Covers xs ys) (right : Covers ys zs) : Covers xs zs :=
  ⟨fun k h => left.keys _ (right.keys k h), fun s h => right.slots _ (left.slots s h)⟩

theorem covers_left (xs ys : List Row) : Covers (join xs ys) xs := by
  constructor
  · intro k h
    simp [join_keys, h]
  · intro s h
    rw [join_definite, Bool.and_eq_true] at h
    exact h.1

theorem covers_right (xs ys : List Row) : Covers (join xs ys) ys := by
  constructor
  · intro k h
    simp [join_keys, h]
  · intro s h
    rw [join_definite, Bool.and_eq_true] at h
    exact h.2

theorem covers_join : Covers zs (join xs ys) ↔ Covers zs xs ∧ Covers zs ys := by
  constructor
  · exact fun h => ⟨h.trans (covers_left ..), h.trans (covers_right ..)⟩
  · rintro ⟨a, b⟩
    constructor
    · intro k h
      rw [join_keys, Bool.or_eq_true] at h
      exact h.elim (a.keys k) (b.keys k)
    · intro s h
      rw [join_definite, Bool.and_eq_true]
      exact ⟨a.slots s h, b.slots s h⟩

theorem merge_stable (h : ∀ v ∈ ys, contains xs v.key = true) : merge xs ys = xs := by
  induction ys with
  | nil => rfl
  | cons v vs ih =>
    change merge (insert xs v) vs = xs
    simp only [insert, h v List.mem_cons_self, ite_true]
    exact ih fun u hu => h u (List.mem_cons_of_mem _ hu)

/-- A true flag is sticky. No reachable join changes just the layout,
so physical equality suffices for the compiler's queue test. -/
theorem stable_iff (ok : Uniform xs) : join xs ys = xs ↔ Covers xs ys := by
  constructor
  · intro eq
    have h := covers_right xs ys
    rwa [eq] at h
  · intro cov
    have same : xs.map (weaken ys) = xs := by
      conv => rhs; rw [← List.map_id xs]
      apply List.map_congr_left
      intro v hv
      cases b : v.maybe
      · have must : definite xs v.key.slot = true := by
          simpa [ok v hv] using b
        simp [weaken, cov.slots _ must]
      · simp [weaken, b]
        rw [← b]
    unfold join
    rw [same]
    apply merge_stable
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact cov.keys _ (contains_iff.mpr ⟨u, hu, rfl⟩)

theorem repeat_join (ok : Uniform xs) (ys : List Row) :
    join (join xs ys) ys = join xs ys :=
  (stable_iff (ok.join_left _)).mpr (covers_right ..)

/-- A successful queue update has a concrete new witness or loses a
definite slot. The latter may happen without increasing the length. -/
theorem change_iff (ok : Uniform xs) :
    join xs ys ≠ xs ↔ (∃ k, contains ys k = true ∧ contains xs k = false) ∨
      ∃ s, definite xs s = true ∧ definite ys s = false := by
  rw [ne_eq, stable_iff ok, show Covers xs ys ↔ _ from
    (Iff.intro (fun c => And.intro c.keys c.slots) (fun c => ⟨c.1, c.2⟩))]
  simp
  grind

end Blood.Compiler.Own.Vacancies
