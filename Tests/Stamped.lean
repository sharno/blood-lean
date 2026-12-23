import Blood.Prove.Stamped.Shift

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

end Blood.Prove.Stamped.Tests
