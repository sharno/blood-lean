import Blood.Compiler.Signature.Search.Binary

namespace Blood.Compiler.Signature.Search

variable {ps : List ParamPath} {lo hi fuel : Nat}

/-- Even an unsorted table cannot make this search go out of
bounds. Correctness as a lower bound needs ordering separately. -/
theorem seek_total (p : ParamPath) (width : ps.length < 2^64)
    (order : lo ≤ hi) (within : hi ≤ ps.length) (fuelFits : hi - lo < 2^fuel) :
    ∃ pos, seek ps (fun q => some (decide (Before q p))) fuel lo hi = some pos ∧
      lo ≤ pos ∧ pos ≤ hi := by
  induction fuel generalizing lo hi with
  | zero =>
    have eq : hi = lo := by simp at fuelFits; omega
    subst hi
    exact ⟨lo, by simp [seek], Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    rw [seek]
    split
    next test =>
      have mid := inside test (Nat.lt_of_le_of_lt within width)
      have read := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le mid.upper within)
      simp only [read, Option.bind_eq_bind, Option.bind_some]
      rw [Nat.pow_succ] at fuelFits
      split
      · obtain ⟨pos, run, left, right⟩ := ih mid.upper within (by have := mid.right; omega)
        exact ⟨pos, run, by have := mid.lower; omega, right⟩
      · obtain ⟨pos, run, left, right⟩ :=
          ih mid.lower (Nat.le_trans (Nat.le_of_lt mid.upper) within) (by have := mid.left; omega)
        exact ⟨pos, run, left, Nat.le_trans right (Nat.le_of_lt mid.upper)⟩
    next h =>
      exact ⟨lo, rfl, Nat.le_refl _, order⟩

theorem restricted_total (p : ParamPath) (width : ps.length < 2^64)
    (within : hi ≤ ps.length) : ∃ pos, restricted ps p hi = some pos ∧ pos ≤ hi := by
  obtain ⟨pos, result, _, bound⟩ :=
    seek_total (fuel := 64) p width (Nat.zero_le _) within (by omega)
  exact ⟨pos, result, bound⟩

end Blood.Compiler.Signature.Search
