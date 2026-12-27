import Tests.Kernel.ScaleUnsigned

namespace Blood.Prove.Numeric.Kernel.Scales
open Blood.Surface.Tests Stamped Witness Clamps

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

theorem low_negative (v : UInt8) (p q : UInt64) {z : Int} (le : z ≤ 0) :
    cutLow (boxU v p q) z = .accept none := by
  simp only [cutLow, boxU]
  grind

theorem high_negative (v : UInt8) (p q : UInt64) {z : Int} (lt : z < 0) :
    cutHigh (boxU v p q) z = .conflict := by
  simp only [cutHigh, boxU]
  grind

theorem floorUCode_eq (v : UInt8) (p q l d : UInt64) (c : Int64) (next : Resume) :
    floorUCode v p q l d c next = (floorU v p q l d c).next next := by
  rw [floorUCode, floorU]
  cases scaledFloor l d c (UInt64.ofNat (upperU v)) with
  | some z => exact lowWord_eq ..
  | none => rfl

theorem capUCode_eq (v : UInt8) (p q h d : UInt64) (c : Int64) (next : Resume) :
    capUCode v v p q h d c next = (capU v p q h d c).next next := by
  rw [capUCode, capU]
  cases scaledTop h d c (UInt64.ofNat (upperU v)) with
  | inRange z => exact highWord_eq ..
  | belowZero | aboveMax => rfl

end Blood.Prove.Numeric.Kernel.Scales
