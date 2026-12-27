import Blood.Prove.Stamped.Clamps

namespace Blood.Prove.Stamped
open Numeric Witness

/-- The high bit supplies the quotient by 2^63. Flipping it leaves
the lower 63 bits unchanged. -/
theorem bias_value (x : Int64) : ((biasInt x).toNat : Int) = x.toInt + 2^63 := by
  obtain ⟨xmin, xmax⟩ := fits_word x
  have sign := repr_sign x
  have range := x.toUInt64.toNat_lt
  have mask : signMask.toNat = 2^63 := by decide
  rw [biasInt, UInt64.toNat_xor, mask]
  have low : (x.toUInt64.toNat ^^^ 2^63) % 2^63 = x.toUInt64.toNat % 2^63 := by
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have high := Nat.xor_div_two_pow (a := x.toUInt64.toNat) (b := 2^63) (n := 63)
  rw [Nat.div_self (by decide)] at high
  have first : x.toUInt64.toNat / 2^63 = 0 ∨ x.toUInt64.toNat / 2^63 = 1 := by omega
  rcases first with h | h <;> rw [h] at high <;> split at sign
  all_goals
    simp only [Nat.zero_xor, Nat.xor_self] at high
    omega

theorem unbias_value (x : UInt64) : (unbiasInt x).toInt = (x.toNat : Int) - 2^63 := by
  have inverse : biasInt (unbiasInt x) = x := by
    change (x ^^^ signMask) ^^^ signMask = x
    rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
  have h := bias_value (unbiasInt x)
  rw [inverse] at h
  omega

/-- Only subtract after the range test. This helper describes the second
half of the nonnegative branch, including the case where no update is needed. -/
def lowerAt (a b : USpan) (k : UInt64) : Option UInt64 :=
  if a.lo > k then
    let low := a.lo - k
    if low > b.lo then some low else none
  else none

/-- Closed-interval comparison on the ordered words. A conflict discards
both proposed updates, even when only the second endpoint is impossible. -/
def orderedDelta (a b : USpan) : ExactDelta → OrderedTighten
  | .belowMin => .conflict
  | .neg mag =>
    if b.hi < mag then .conflict else
      let high := b.hi - mag
      if high < a.lo then .conflict else
        let low := a.lo + mag
        .bounds (if high < a.hi then some high else none)
          (if low > b.lo then some low else none)
  | .nonNeg k =>
    if k < a.hi ∧ b.hi < a.hi - k then
      let high := b.hi + k
      if high < a.lo then .conflict else .bounds (some high) (lowerAt a b k)
    else .bounds none (lowerAt a b k)

/-- Unbounded specification. Emitted replacements lie between the
original endpoints, so conversion to UInt64 is lossless. -/
def orderedSpec (a b : USpan) (z : Int) : OrderedTighten :=
  let hi := (b.hi.toNat : Int) + z
  let lo := (a.lo.toNat : Int) - z
  if hi < a.lo.toNat then .conflict else
    .bounds (if hi < a.hi.toNat then some (UInt64.ofNat hi.toNat) else none)
      (if b.lo.toNat < lo then some (UInt64.ofNat lo.toNat) else none)

private theorem lowerAt_eq (a b : USpan) (k : UInt64) :
    lowerAt a b k = if (b.lo.toNat : Int) < a.lo.toNat - (k.toNat : Int) then
      some (UInt64.ofNat ((a.lo.toNat : Int) - k.toNat).toNat) else none := by
  unfold lowerAt
  split
  · rename_i pos
    have le : k ≤ a.lo := by
      rw [UInt64.le_iff_toNat_le]
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at pos
      omega
    simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ le]
    split <;> split <;> try omega
    · congr 1
      rw [← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ le, UInt64.toNat_ofNat']
      have := a.lo.toNat_lt
      omega
    · rfl
  · rename_i small
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at small
    rw [ite_eq_right (by omega)]

private theorem ordered_negative (a b : USpan) (m : UInt64) :
    orderedDelta a b (.neg m) = orderedSpec a b (-(m.toNat : Int)) := by
  have top := b.hi.toNat_lt
  simp only [orderedDelta, orderedSpec]
  split
  · rename_i under
    rw [UInt64.lt_iff_toNat_lt] at under
    split <;> first | rfl | omega
  · rename_i valid
    have le : m ≤ b.hi := by
      rw [UInt64.lt_iff_toNat_lt] at valid
      rw [UInt64.le_iff_toNat_le]
      omega
    simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ le,
      UInt64.toNat_add]
    rw [UInt64.le_iff_toNat_le] at le
    split
    · split <;> first | rfl | omega
    · have fits : a.lo.toNat + m.toNat < 2^64 := by omega
      have no : ¬ (b.hi.toNat : Int) + -(m.toNat : Int) < a.lo.toNat := by omega
      rw [ite_eq_right no, Nat.mod_eq_of_lt fits]
      congr 1
      · split <;> split <;> try omega
        · congr 1
          rw [← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le),
            UInt64.toNat_ofNat']
          omega
        · rfl
      · split <;> split <;> try omega
        · congr 1
          rw [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_ofNat']
          omega
        · rfl

theorem orderedDelta_exact (a b : USpan) (order : a.lo ≤ a.hi) (d : ExactDelta) :
    orderedDelta a b d = orderedSpec a b d.value := by
  cases d with
  | belowMin =>
    have := b.hi.toNat_lt
    rw [ExactDelta.value]
    simp only [orderedDelta, orderedSpec]
    split <;> first | rfl | omega
  | neg m => exact ordered_negative a b m
  | nonNeg k =>
    rw [UInt64.le_iff_toNat_le] at order
    have := a.hi.toNat_lt
    rw [ExactDelta.value]
    simp only [orderedDelta, orderedSpec, lowerAt_eq]
    have guard : (k < a.hi ∧ b.hi < a.hi - k) ↔ b.hi.toNat + k.toNat < a.hi.toNat := by
      by_cases h : k ≤ a.hi
      · simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ h]
        omega
      · rw [UInt64.le_iff_toNat_le] at h
        simp only [UInt64.lt_iff_toNat_lt]
        omega
    simp only [guard]
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
    by_cases tighten : b.hi.toNat + k.toNat < a.hi.toNat
    · have fits : b.hi.toNat + k.toNat < 2^64 := by omega
      have less : (b.hi.toNat : Int) + k.toNat < a.hi.toNat := by omega
      rw [ite_eq_left tighten, Nat.mod_eq_of_lt fits, ite_eq_left less]
      have cmp : (b.hi.toNat : Int) + k.toNat < a.lo.toNat ↔ b.hi.toNat + k.toNat < a.lo.toNat := by omega
      simp only [cmp]
      split
      · rfl
      · congr 2
    · have full : ¬ (b.hi.toNat : Int) + k.toNat < a.hi.toNat := by omega
      have ok : ¬ (b.hi.toNat : Int) + k.toNat < a.lo.toNat := by omega
      rw [ite_eq_right tighten, ite_eq_right ok, ite_eq_right full]

end Blood.Prove.Stamped
