import Blood.Prove.Stamped.Difference

namespace Blood.Prove.Stamped
open Numeric

/-- Mathematical interpretation of the payload of an unsigned span. -/
def boxU (w : UInt8) (l h : UInt64) : Range := ⟨⟨.unsigned, w⟩, l.toNat, h.toNat⟩

/-- Mathematical interpretation of the payload of a signed span. -/
def boxI (w : UInt8) (l h : Int64) : Range := ⟨⟨.signed, w⟩, l.toInt, h.toInt⟩

/-- An unsigned upper clamp with a machine-word candidate. -/
def highU (w : UInt8) (l h z : UInt64) : Cut :=
  if z < l then .conflict
  else if z < h then .accept (some (.unsigned w l z)) else .accept none

/-- An unsigned lower clamp with a machine-word candidate. -/
def lowU (w : UInt8) (l h z : UInt64) : Cut :=
  if h < z then .conflict
  else if l < z then .accept (some (.unsigned w z h)) else .accept none

/-- A signed upper clamp with a machine-word candidate. -/
def highI (w : UInt8) (l h z : Int64) : Cut :=
  if z < l then .conflict
  else if z < h then .accept (some (.signed w l z)) else .accept none

/-- A signed lower clamp with a machine-word candidate. -/
def lowI (w : UInt8) (l h z : Int64) : Cut :=
  if h < z then .conflict
  else if l < z then .accept (some (.signed w z h)) else .accept none

theorem highU_eq (w : UInt8) (l h z : UInt64) :
    highU w l h z = cutHigh (boxU w l h) z.toNat := by
  simp [highU, cutHigh, boxU, Range.encode, UInt64.lt_iff_toNat_lt]

theorem lowU_eq (w : UInt8) (l h z : UInt64) :
    lowU w l h z = cutLow (boxU w l h) z.toNat := by
  simp [lowU, cutLow, boxU, Range.encode, UInt64.lt_iff_toNat_lt]

theorem highI_eq (w : UInt8) (l h z : Int64) :
    highI w l h z = cutHigh (boxI w l h) z.toInt := by
  simp [highI, cutHigh, boxI, Range.encode, Int64.lt_iff_toInt_lt]

theorem lowI_eq (w : UInt8) (l h z : Int64) :
    lowI w l h z = cutLow (boxI w l h) z.toInt := by
  simp [lowI, cutLow, boxI, Range.encode, Int64.lt_iff_toInt_lt]

end Blood.Prove.Stamped
