import Blood.Prove.Stamped.Clamps

namespace Blood.Prove.Stamped
open Numeric

/-- The explicit width checks on a signed reach in tighten_spans. -/
def reachI (w : UInt8) (l h z : Int64) : Cut :=
  if z.toInt < lowerI w ∨ z < l then .conflict
  else if z.toInt ≤ upperI w ∧ z < h then .accept (some (.signed w l z))
  else .accept none

/-- The explicit width checks on the signed floor in tighten_spans. -/
def floorI (w : UInt8) (l h z : Int64) : Cut :=
  if upperI w < z.toInt ∨ h < z then .conflict
  else if lowerI w ≤ z.toInt ∧ l < z then .accept (some (.signed w z h))
  else .accept none

/-- Failure of checked addition implies a contradiction only if the
upper reach would lie below every signed machine word. -/
def upperStepI (w : UInt8) (l h y : Int64) : Option Int64 → Cut
  | none => .accept none
  | some step => match checkedAdd y step with
    | some z => reachI w l h z
    | none => if step < 0 then .conflict else .accept none

/-- Failure at the floor has the opposite sign test. -/
def lowerStepI (w : UInt8) (l h x : Int64) : Option Int64 → Cut
  | none => .accept none
  | some step => match checkedAdd x step with
    | some z => floorI w l h z
    | none => if step > 0 then .conflict else .accept none

variable {w : UInt8} {l h : Int64}

theorem reachI_eq (ok : (boxI w l h).Good) (z : Int64) :
    reachI w l h z = cutHigh (boxI w l h) z.toInt := by
  rw [← highI_eq]
  simp only [reachI, highI, boxI, Range.Good, Format.lo, Format.hi, Int64.lt_iff_toInt_lt] at *
  grind

theorem floorI_eq (ok : (boxI w l h).Good) (z : Int64) :
    floorI w l h z = cutLow (boxI w l h) z.toInt := by
  rw [← lowI_eq]
  simp only [floorI, lowI, boxI, Range.Good, Format.lo, Format.hi, Int64.lt_iff_toInt_lt] at *
  grind

theorem upperStepI_eq (ok : (boxI w l h).Good) (y step : Int64) :
    upperStepI w l h y (some step) = cutHigh (boxI w l h) (y.toInt + step.toInt) := by
  rw [upperStepI, checkedAdd_exact]
  cases eq : represent (y.toInt + step.toInt) with
  | some z =>
    rw [← represent_some.mp eq]
    exact reachI_eq ok z
  | none =>
    have overflow := represent_none.mp eq
    have a := fits_word l
    have b := fits_word h
    have c := fits_word y
    simp only [cutHigh, boxI, Int64.lt_iff_toInt_lt, Int64.toInt_zero, Fits] at *
    grind

theorem lowerStepI_eq (ok : (boxI w l h).Good) (x step : Int64) :
    lowerStepI w l h x (some step) = cutLow (boxI w l h) (x.toInt + step.toInt) := by
  rw [lowerStepI, checkedAdd_exact]
  cases eq : represent (x.toInt + step.toInt) with
  | some z =>
    rw [← represent_some.mp eq]
    exact floorI_eq ok z
  | none =>
    have overflow := represent_none.mp eq
    have a := fits_word l
    have b := fits_word h
    have c := fits_word x
    simp only [cutLow, boxI, gt_iff_lt, Int64.lt_iff_toInt_lt, Int64.toInt_zero, Fits] at *
    grind

end Blood.Prove.Stamped
