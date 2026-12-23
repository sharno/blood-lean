import Blood.Prove.Stamped.Disequality
import Blood.Prove.Stamped.Order
import Blood.Prove.Stamped.Multiply

namespace Blood.Prove.Stamped.Tests

-- Stamps distinguish formats even for singleton zero.
example : sameIntFamily (.signed 16 0 0) (.unsigned 16 0 0) = false := by decide
example : sameIntFamily (.signed 16 0 0) (.signed 32 0 0) = false := by decide
example : sameIntFamily (.signed 16 0 3) (.signed 16 (-5) (-3)) = true := by decide

example : shiftExact (.signed 64 0 Int64.maxValue) Int64.minValue =
    some (.signed 64 Int64.minValue (-1)) := by decide
example : shiftExact (.signed 64 (-1) 0) Int64.minValue = none := by decide
example : shiftExact (.signed 63 0 (Int64.ofInt (2^62 - 1))) Int64.minValue = none := by decide
example : shiftExact (.unsigned 64 9223372036854775808 9223372036854775810) Int64.minValue =
    some (.unsigned 64 0 2) := by decide
example : shiftExact (.unsigned 8 0 254) 1 = some (.unsigned 8 1 255) := by decide
example : shiftExact (.unsigned 8 0 255) 1 = none := by decide
example : shiftExact (.unsigned 0 0 0) 1 = none := by decide
example : shiftExact (.signed 0 0 0) 0 = some (.signed 0 0 0) := by decide

example : shiftExact (.float32 0 0 true) 0 = some (.float32 0 0 true) := by decide
example : shiftExact (.float64 0 0 false) 1 = none := by decide

private def byte := Span.unsigned 8 1 85

example : scaleExact byte 3 = some (some (.unsigned 8 3 255)) := by decide
example : scaleExact byte 4 = some none := by decide
example : scaleExact byte 0 = some none := by decide
example : reflectSpan 255 byte = some (some (.unsigned 8 170 254)) := by decide
example : reflectSpan 256 byte = some none := by decide
example : scaleExact (.signed 8 (-64) 63) 2 = some (some (.signed 8 (-128) 126)) := by decide
example : scaleExact (.signed 8 (-64) 63) 3 = some none := by decide
example : reflectSpan (-1) (.signed 8 (-64) 63) = some (some (.signed 8 (-64) 63)) := by decide
example : reflectSpan 0 (.signed 8 (-128) (-128)) = some none := by decide
example : joinSpan (.signed 8 (-100) 0) (.signed 16 20 200) =
    some (.signed 16 (-100) 200) := by decide
example : joinSpan byte (.signed 8 1 85) = none := by decide
example : point (.unsigned 64 9223372036854775808 9223372036854775808) = none := by decide
example : point (.unsigned 64 9223372036854775807 9223372036854775807) =
    some Int64.maxValue := by decide

-- The validity hypothesis cannot simply be dropped. Inverted endpoints
-- can violate the bound on a product formed after checking only the high end.
example : scaleExact (.unsigned 64 9223372036854775808 1) 2 = none := by decide

private def small := Span.unsigned 8 1 3
private def high := Span.unsigned 8 255 255
private def signed := Span.signed 8 (-64) 63
private def sixtyFour := Span.signed 8 64 64

example : tightenNe small (.unsigned 8 1 1) =
    some (.narrowed (.unsigned 8 2 3)) := by decide
example : tightenNe small (.unsigned 8 2 2) = some .same := by decide
example : tightenNe small (.unsigned 8 3 3) =
    some (.narrowed (.unsigned 8 1 2)) := by decide
example : tightenNe small (.unsigned 16 1 1) = some .same := by decide
example : tightenNe small small = some .same := by decide
example : tightenNe high high = some .conflict := by decide
example : tightenNe signed (.signed 8 (-64) (-64)) =
    some (.narrowed (.signed 8 (-63) 63)) := by decide
example : tightenNe (.signed 64 Int64.maxValue Int64.maxValue)
    (.signed 64 Int64.maxValue Int64.maxValue) = some .conflict := by decide
example : tightenNe (.signed 64 Int64.minValue Int64.minValue)
    (.signed 64 Int64.minValue Int64.minValue) = some .conflict := by decide

example : checkAdd 8 false small (.unsigned 8 252 252) = .holds := by decide
example : checkAdd 8 false small high = .breaks := by decide
example : checkAdd 16 false small high = .unshown := by decide
example : checkAdd 8 true signed sixtyFour = .holds := by decide
example : checkAdd 8 true sixtyFour sixtyFour = .unshown := by decide
example : checkAdd 64 true (.signed 64 Int64.maxValue Int64.maxValue)
    (.signed 64 Int64.maxValue Int64.maxValue) = .unshown := by decide
example : checkSub 8 true false signed sixtyFour = .holds := by decide
example : checkSub 8 true false sixtyFour signed = .unshown := by decide
example : checkSub 8 false false small high = .breaks := by decide
example : checkSub 8 false false small small = .unshown := by decide

-- v0 + 1 ≤ v1 and v1 < v2 imply v0 + 2 ≤ v2.
private def facts : List Witness.Guard :=
  [⟨0, 1, 1, 0, .inclusive⟩, ⟨1, 0, 2, 0, .strict⟩]

private def difference (ids : List UInt32) :=
  checkSub 8 false (orderProof facts ids ⟨2, 0⟩ ⟨0, 2⟩) small small

example : difference [0, 1] = .holds := by decide
example : difference [1, 0] = .unshown := by decide
example : orderProof facts [0, 1] ⟨2, 0⟩ ⟨0, 3⟩ = false := by decide
example : orderProof facts [0, 1] ⟨0, 2⟩ ⟨2, 0⟩ = false := by decide
example : orderProof facts [0, 1] ⟨2, Int64.maxValue⟩ ⟨0, -1⟩ = false := by decide

example : signedProduct 8 (-3) 4 (-5) 6 = some (-20, 24) := by decide
example : signedProduct 8 (-128) 127 1 1 = some (-128, 127) := by decide
example : signedProduct 8 (-128) 127 (-1) 1 = none := by decide
example : signedProduct 64 Int64.minValue 0 0 1 = some (Int64.minValue, 0) := by decide
example : signedProduct 64 Int64.minValue 0 (-1) 1 = none := by decide
example : signedProduct 0 0 0 0 0 = none := by decide
example : signedProduct 65 0 0 0 0 = none := by decide
example : signedProduct 64 1 0 0 0 = none := by decide
example : signedProduct 64 0 0 1 0 = none := by decide

private def u := Span.unsigned 8 1 17
private def v := Span.unsigned 8 15 15
private def z := Span.unsigned 8 0 0
private def large := Span.unsigned 8 18 18

example : checkMul 8 false u v = .holds := by decide
example : checkMul 8 false z large = .holds := by decide
example : checkMul 8 false u large = .unshown := by decide
example : checkMul 8 false v large = .breaks := by decide
example : checkMul 8 true (.signed 8 (-16) 14) (.signed 8 0 8) = .holds := by decide
example : checkMul 8 true (.signed 8 (-16) 14) (.signed 8 (-8) 8) = .unshown := by decide
example : checkMul 8 true (.signed 8 0 8) (.signed 8 0 8) = .holds := by decide
example : checkMul 8 true u v = .unshown := by decide

end Blood.Prove.Stamped.Tests
