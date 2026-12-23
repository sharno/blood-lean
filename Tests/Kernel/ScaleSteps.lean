import Tests.Kernel.ScaleUnsigned

namespace Blood.Prove.Numeric.Kernel.Scales
open Blood.Surface.Tests Stamped Witness Clamps

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

variable {k c : Int64}

theorem mulGuard_eq (x : UInt64) (positive : 0 < k.toInt) :
    mulGuard x k.toUInt64 =
      some (decide (k.toInt * x.toNat ≤ (Interval.ceiling : Int))) := by
  rw [mulGuard, divide, ite_eq_right (scale_ne_zero positive), Option.bind_some,
    Option.some.injEq, decide_eq_decide, UInt64.le_iff_toNat_le, UInt64.toNat_div,
    word_exact (Nat.le_refl _)]
  have eq := scaled_word positive
  rw [Nat.le_div_iff_mul_le (by omega), ← Int.ofNat_le, Int.natCast_mul, eq, Int.mul_comm]

theorem prod_ok {x : UInt64} (positive : 0 < k.toInt)
    (fits : k.toInt * x.toNat ≤ (Interval.ceiling : Int)) :
    ∃ prod, narrow (x.toNat * k.toUInt64.toNat) = some prod ∧
      (prod.toNat : Int) = k.toInt * x.toNat := by
  have eq : (↑(x.toNat * k.toUInt64.toNat) : Int) = k.toInt * x.toNat := by
    rw [Int.natCast_mul, scaled_word positive, Int.mul_comm]
  have le := Int.ofNat_le.mp (Int.le_trans (Int.le_of_eq eq) fits)
  exact ⟨_, narrow_ok le, by rw [word_exact le, eq]⟩

theorem low_negative (v : UInt8) (p q : UInt64) {z : Int} (le : z ≤ 0) :
    cutLow (boxU v p q) z = .accept none := by
  simp only [cutLow, boxU]
  grind

theorem high_negative (v : UInt8) (p q : UInt64) {z : Int} (lt : z < 0) :
    cutHigh (boxU v p q) z = .conflict := by
  simp only [cutHigh, boxU]
  grind

theorem mag_exact (neg : c.toInt < 0) : ((0 - c.toUInt64).toNat : Int) = -c.toInt := by
  rw [negative_repr neg, Int.toNat_of_nonneg (by omega)]

theorem cast_positive (pos : 0 ≤ c.toInt) : (c.toUInt64.toNat : Int) = c.toInt := by
  rw [positive_repr pos, Int.toNat_of_nonneg pos]

theorem floorFrom_eq (v : UInt8) (p q prod : UInt64) (c : Int64) (next : Resume) :
    floorFrom v p q prod c next = (floorU (boxU v p q) prod.toNat c.toInt).next next := by
  simp only [floorFrom, floorU, Int.ofNat_le.mpr (word_bound prod), ↓reduceIte, decide_eq_true_eq,
    Int64.le_iff_toInt_le, Int64.toInt_zero]
  split
  · rename_i le
    simp only [le, true_and]
    have finish (mag : UInt64) (eq : (mag.toNat : Int) = -c.toInt) :
        ((sumTooBig prod mag (UInt64.ofNat (upperU v))).bind fun bad =>
          if bad then some .conflict else
            (narrow (prod.toNat + mag.toNat)).bind fun z => lowWord v p q z next) =
        Cut.next next (if (boxU v p q).fmt.hi < prod.toNat - c.toInt then .conflict
          else cutLow (boxU v p q) (prod.toNat - c.toInt)) := by
      have upper := (widths v).1
      simp only [sumTooBig_eq, word_exact upper, Option.bind_some, decide_eq_true_eq]
      change _ = Cut.next next (if (upperU v : Int) < _ then _ else _)
      split
      · rw [ite_eq_left (show (upperU v : Int) < prod.toNat - c.toInt by omega)]; rfl
      · have ok : prod.toNat + mag.toNat ≤ Interval.ceiling := by omega
        rw [ite_eq_right (show ¬ (upperU v : Int) < prod.toNat - c.toInt by omega),
          narrow_ok ok, Option.bind_some, lowWord_eq, lowU_eq, word_exact ok,
          Int.natCast_add, eq, Int.sub_eq_add_neg]
    split
    · subst c
      exact finish 0 (by decide)
    · rename_i nz
      have neg : c.toInt < 0 := by
        rw [← Int64.toInt_inj, Int64.toInt_zero] at nz
        omega
      rw [magnitude_exact neg, Option.bind_some]
      exact finish _ (mag_exact neg)
  · rename_i pos
    have eq := cast_positive (c := c) (by omega)
    simp only [pos, false_and, ↓reduceIte, gt_iff_lt]
    split
    · rename_i high
      have le := UInt64.le_of_lt high
      rw [subtract_ok le, Option.bind_some, lowWord_eq, lowU_eq, UInt64.toNat_sub_of_le _ _ le,
        Int.natCast_sub (UInt64.le_iff_toNat_le.mp le), eq]
    · rename_i small
      rw [UInt64.lt_iff_toNat_lt] at small
      rw [lowWord_eq, lowU_eq, UInt64.toNat_zero, Int.natCast_zero,
        low_negative v p q (Int.le_refl _), low_negative v p q (by omega)]

theorem floorUCode_eq (v : UInt8) (p q l : UInt64) (c : Int64)
    (positive : 0 < k.toInt) (next : Resume) :
    floorUCode v p q l k.toUInt64 c next =
      (floorU (boxU v p q) (k.toInt * l.toNat) c.toInt).next next := by
  simp only [floorUCode, mulGuard_eq l positive, Option.bind_some, decide_eq_true_eq]
  split
  · rename_i fits
    obtain ⟨prod, mul, eq⟩ := prod_ok positive fits
    rw [mul, Option.bind_some, floorFrom_eq, eq]
  · rename_i overflow
    simp only [floorU, overflow, ↓reduceIte, Int64.le_iff_toInt_le, Int64.toInt_zero]
    split <;> rfl

theorem capFrom_eq (w : UInt8) (p q prod : UInt64) (c : Int64) (next : Resume) :
    capFrom w w p q prod c next = (capU (boxU w p q) prod.toNat c.toInt).next next := by
  simp only [capFrom, capU, Int.ofNat_le.mpr (word_bound prod), true_and,
    decide_eq_true_eq, Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  split
  · rename_i neg
    have eq := mag_exact neg
    rw [magnitude_exact neg, Option.bind_some]
    simp only [neg, true_or, ↓reduceIte]
    split
    · rename_i small
      rw [UInt64.lt_iff_toNat_lt] at small
      rw [high_negative w p q (by omega)]
      rfl
    · rename_i fits
      rw [UInt64.lt_iff_toNat_lt] at fits
      have le := UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt fits)
      rw [subtract_ok le, Option.bind_some, highWord_eq, highU_eq, UInt64.toNat_sub_of_le _ _ le,
        Int.natCast_sub (UInt64.le_iff_toNat_le.mp le), eq, Int.sub_neg]
  · rename_i nonneg
    have eq := cast_positive (Int.le_of_not_gt nonneg)
    have upper := (widths w).1
    simp only [sumFits_eq, word_exact upper, Option.bind_some, decide_eq_true_eq,
      nonneg, false_or]
    change _ = Cut.next next (if _ ≤ (upperU w : Int) then _ else _)
    split
    · rename_i fits
      have good := Nat.le_trans fits upper
      rw [ite_eq_left (show (prod.toNat : Int) + c.toInt ≤ upperU w by omega), narrow_ok good,
        Option.bind_some, highWord_eq, highU_eq, word_exact good, Int.natCast_add, eq]
    · rw [ite_eq_right (show ¬ (prod.toNat : Int) + c.toInt ≤ upperU w by omega)]
      rfl

theorem capUCode_eq (v : UInt8) (p q h : UInt64) (c : Int64)
    (positive : 0 < k.toInt) (next : Resume) :
    capUCode v v p q h k.toUInt64 c next =
      (capU (boxU v p q) (k.toInt * h.toNat) c.toInt).next next := by
  simp only [capUCode, mulGuard_eq h positive, Option.bind_some, decide_eq_true_eq]
  split
  · rename_i fits
    obtain ⟨prod, mul, eq⟩ := prod_ok positive fits
    rw [mul, Option.bind_some, capFrom_eq, eq]
  · rename_i overflow
    simp only [capU, overflow, false_and, ↓reduceIte]
    rfl

end Blood.Prove.Numeric.Kernel.Scales
