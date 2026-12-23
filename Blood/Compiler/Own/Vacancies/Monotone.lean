import Blood.Compiler.Own.Vacancies.Capacity

namespace Blood.Compiler.Own.Vacancies

variable {xs ys : List Row} {s : Slot}

theorem Covers.has_slot (h : Covers xs ys) (hit : present ys s = true) :
    present xs s = true := by
  obtain ⟨k, hk, rfl⟩ := present_key.mp hit
  exact contains_present (h.keys _ hk)

/-- A more conservative predecessor cannot lose an occupied alternative
while still remembering the witness. -/
theorem Covers.has_maybe (h : Covers xs ys) (hit : uncertain ys s = true) :
    uncertain xs s = true := by
  have has := h.has_slot (uncertain_present hit)
  cases miss : uncertain xs s with
  | true => rfl
  | false =>
    have must := h.slots s (by simp [definite, has, miss])
    simp [definite, hit] at must

theorem Covers.take (h : Covers xs ys) (k : Key) :
    Covers (take xs k) (take ys k) := by
  constructor
  · intro a hit
    rw [take_keys, Bool.or_eq_true] at hit ⊢
    exact hit.imp (h.keys _) id
  · intro t fact
    rw [take_definite, Bool.or_eq_true] at fact ⊢
    apply fact.imp (h.slots _)
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    intro caseX
    refine ⟨caseX.1, ?_⟩
    cases yes : uncertain ys t
    · rfl
    · have no := h.has_maybe yes
      simp [caseX.2] at no

theorem Covers.refill (h : Covers xs ys) (s : Slot) :
    Covers (refill xs s).2 (refill ys s).2 := by
  constructor
  · intro k hit
    rw [refill_keys, Bool.and_eq_true] at hit ⊢
    exact ⟨h.keys _ hit.1, hit.2⟩
  · intro t hit
    rw [refill_definite, Bool.and_eq_true] at hit ⊢
    exact ⟨h.slots _ hit.1, hit.2⟩

theorem Covers.step (h : Covers xs ys) (op : Event) : Covers (step xs op) (step ys op) := by
  cases op with
  | remove k => exact h.take k
  | store t => exact h.refill t

/-- A physical fixed point certifies semantic coverage, even without a
uniqueness or uniformity hypothesis on the input table. -/
theorem Covers.of_unchanged (eq : join xs ys = xs) : Covers xs ys :=
  eq ▸ covers_right xs ys

end Blood.Compiler.Own.Vacancies
