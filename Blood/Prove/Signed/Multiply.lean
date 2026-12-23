import Blood.Prove.Signed.Basic

namespace Blood.Prove

/-- Exactly the exceptional case in the two negative-unit arms. -/
def negateChecked (a : Int64) : Option Int64 :=
  if a = Int64.minValue then none else some (0 - a)

/-- The two zero shortcuts, two identities and two checked negations
precede the division test in mul_i64. -/
def checkedMul (a b : Int64) : Option Int64 :=
  if a = 0 || b = 0 then some 0
  else if a = 1 then some b
  else if b = 1 then some a
  else if a = -1 then negateChecked b
  else if b = -1 then negateChecked a
  else
    let p := a * b
    if p / a != b then none else some p

theorem negateChecked_eq (a v : Int64) :
    negateChecked a = some v ↔ v.toInt = -a.toInt := by
  have ha := fits_word a
  have hv := fits_word v
  unfold Fits at *
  simp only [negateChecked, ← Int64.toInt_inj, Int64.toInt_minValue]
  split
  · simp only [reduceCtorEq, false_iff]
    omega
  rw [Option.some.injEq, ← Int64.toInt_inj, Int64.toInt_sub, Int64.toInt_zero,
    fits_bmod (by unfold Fits; omega)]
  omega

/-- If dividing the wrapped product recovers the other factor, then the
unbounded product actually fits. The difference is both a multiple of
2^64 and a signed remainder smaller than the first factor in magnitude. -/
theorem reverse_product {a b : Int64} (nz : a.toInt ≠ 0) (neg : a.toInt ≠ -1) :
    a * b / a = b ↔ (a * b).toInt = a.toInt * b.toInt := by
  rw [← Int64.toInt_inj, tdiv_eq _ _ nz neg]
  constructor
  · intro eq
    have small : Fits ((a * b).toInt.tmod a.toInt) := by
      have lt : ((a * b).toInt.tmod a.toInt).natAbs < a.toInt.natAbs := by
        rw [Int.natAbs_tmod]
        exact Nat.mod_lt _ (Int.natAbs_pos.mpr nz)
      have ha := fits_word a
      unfold Fits at *
      omega
    have same := fits_bmod small
    rw [Int.tmod_def, eq] at same
    have congruent : ((a * b).toInt - a.toInt * b.toInt).bmod (2^64) = 0 := by
      rw [Int64.toInt_mul, Int.bmod_sub_bmod, Int.sub_self]
      rfl
    exact Int.sub_eq_zero.mp (same.symm.trans congruent)
  · intro exactProduct
    rw [exactProduct, Int.mul_tdiv_cancel_left _ nz]

private theorem negOne : Int64.toInt (-1) = -1 := by decide

theorem checkedMul_eq (a b p : Int64) :
    checkedMul a b = some p ↔ p.toInt = a.toInt * b.toInt := by
  unfold checkedMul
  split
  · rename_i zero
    simp only [Bool.or_eq_true, decide_eq_true_eq] at zero
    rcases zero with rfl | rfl <;>
      simp only [Int64.toInt_zero, Int.zero_mul, Int.mul_zero, Option.some.injEq,
        ← Int64.toInt_inj, eq_comm]
  · rename_i nonzero
    split
    · rename_i unit
      subst a
      simp only [Int64.toInt_one, Int.one_mul, Option.some.injEq, ← Int64.toInt_inj, eq_comm]
    split
    · rename_i unit
      subst b
      simp only [Int64.toInt_one, Int.mul_one, Option.some.injEq, ← Int64.toInt_inj, eq_comm]
    split
    · rename_i unit
      subst a
      rw [negOne, Int.neg_one_mul, negateChecked_eq]
    rename_i neg
    split
    · rename_i unit
      subst b
      rw [negOne, Int.mul_neg_one, negateChecked_eq]
    have nz : a.toInt ≠ 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, ← Int64.toInt_inj, Int64.toInt_zero] at nonzero
      exact fun h => nonzero (.inl h)
    have hn : a.toInt ≠ -1 := by rwa [← negOne, ne_eq, Int64.toInt_inj]
    simp only [bne_iff_ne, ne_eq, reverse_product nz hn]
    split
    · rename_i wrapped
      simp only [reduceCtorEq, false_iff]
      intro eq
      have fits := fits_word p
      rw [eq] at fits
      exact wrapped ((Int64.toInt_mul a b).trans (fits_bmod fits))
    · rename_i same
      have exactProduct := Decidable.of_not_not same
      rw [Option.some.injEq, ← Int64.toInt_inj, exactProduct, eq_comm]

theorem checkedMul_exact (a b : Int64) :
    checkedMul a b = represent (a.toInt * b.toInt) :=
  represent_exact (checkedMul_eq a b)

end Blood.Prove
