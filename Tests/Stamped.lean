import Blood.Prove.Stamped.Validity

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

end Blood.Prove.Stamped.Tests
