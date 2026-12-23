import Blood.Prove.Stamped.Clamps

namespace Blood.Prove.Stamped
open Numeric

/-- Unsigned reach. The negative case rejects a negative result before
subtracting. A positive sum past the left width cannot tighten. -/
def upperStepU (w : UInt8) (l h y : UInt64) : Option Int64 → Cut
  | none => .accept none
  | some step =>
    if step < 0 then
      let mag := 0 - step.toUInt64
      if y < mag then .conflict else highU w l h (y - mag)
    else if y.toNat + step.toUInt64.toNat ≤ upperU w then highU w l h (y + step.toUInt64)
    else .accept none

/-- Unsigned floor. A positive sum past the right width rules out
the entire interval. A negative bound has no effect. -/
def lowerStepU (w : UInt8) (l h x : UInt64) : Option Int64 → Cut
  | none => .accept none
  | some step =>
    if step > 0 then
      if upperU w < x.toNat + step.toUInt64.toNat then .conflict
      else lowU w l h (x + step.toUInt64)
    else
      let mag := 0 - step.toUInt64
      if x ≥ mag then lowU w l h (x - mag) else .accept none

variable {w : UInt8} {l h : UInt64}

theorem sum_exact {x y : UInt64} (bound : x.toNat + y.toNat ≤ upperU w) :
    (x + y).toNat = x.toNat + y.toNat := by
  have top := (widths w).1
  unfold Interval.ceiling at top
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]

theorem nonpositive_repr {x : Int64} (nonpos : x.toInt ≤ 0) :
    (0 - x.toUInt64).toNat = (-x.toInt).toNat := by
  by_cases zero : x = 0
  · subst x
    rfl
  · exact negative_repr (by simp only [← Int64.toInt_inj, Int64.toInt_zero] at zero; omega)

theorem upperStepU_eq (ok : (boxU w l h).Good) (y : UInt64) (step : Int64) :
    upperStepU w l h y (some step) = cutHigh (boxU w l h) (y.toNat + step.toInt) := by
  simp only [upperStepU, Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  split
  · rename_i neg
    have mag := negative_repr neg
    split
    · rename_i bad
      rw [UInt64.lt_iff_toNat_lt] at bad
      exact (ite_eq_left (show (y.toNat : Int) + step.toInt < (boxU w l h).lo by
        dsimp [boxU]; omega)).symm
    · rename_i fits
      have le : 0 - step.toUInt64 ≤ y := UInt64.le_iff_toNat_le.mpr
        (Nat.le_of_not_gt (mt UInt64.lt_iff_toNat_lt.mpr fits))
      rw [highU_eq, UInt64.toNat_sub_of_le _ _ le]
      rw [UInt64.le_iff_toNat_le] at le
      congr 1
      omega
  · rename_i pos
    have conv := positive_repr (Int.le_of_not_gt pos)
    split
    · rename_i fits
      rw [highU_eq, sum_exact fits]
      congr 1
      omega
    · simp only [boxU, Range.Good, Format.lo, Format.hi, cutHigh] at *
      grind

theorem lowerStepU_eq (ok : (boxU w l h).Good) (x : UInt64) (step : Int64) :
    lowerStepU w l h x (some step) = cutLow (boxU w l h) (x.toNat + step.toInt) := by
  simp only [lowerStepU, gt_iff_lt, Int64.lt_iff_toInt_lt, Int64.toInt_zero, ge_iff_le]
  split
  · rename_i pos
    have conv := positive_repr (Int.le_of_lt pos)
    split
    · simp only [boxU, Range.Good, Format.lo, Format.hi, cutLow] at *
      grind
    · rename_i fits
      rw [lowU_eq, sum_exact (Nat.le_of_not_gt fits)]
      congr 1
      omega
  · rename_i neg
    have mag := nonpositive_repr (Int.le_of_not_gt neg)
    split
    · rename_i fits
      rw [lowU_eq, UInt64.toNat_sub_of_le _ _ fits]
      rw [UInt64.le_iff_toNat_le] at fits
      congr 1
      omega
    · simp only [boxU, cutLow, UInt64.le_iff_toNat_le] at *
      grind

end Blood.Prove.Stamped
