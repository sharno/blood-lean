import Blood.Prove.Stamped.Offset

namespace Blood.Prove.Stamped.Tests

private def a := Span.unsigned 8 3 200
private def b := Span.unsigned 16 1 100
private def whole := Span.signed 64 Int64.minValue Int64.maxValue
private def zero := Span.signed 64 0 0
private def bottom := Span.signed 64 Int64.minValue Int64.minValue
private def top := Span.signed 64 Int64.maxValue Int64.maxValue
private def first := Span.unsigned 64 0 0
private def last := Span.unsigned 64 0xffffffffffffffff 0xffffffffffffffff

example : refineOffsets a 3 b (-2) .strict =
    .narrowed (some (.unsigned 8 3 94)) (some (.unsigned 16 9 100)) := by decide
example : refineOffsets whole (-3) (.signed 8 (-20) 100) 2 .inclusive =
    .narrowed (some (.signed 64 Int64.minValue 105)) none := by decide
example : refineOffsets whole 0 zero 0 .strict =
    .narrowed (some (.signed 64 Int64.minValue (-1))) none := by decide
example : refineOffsets zero 0 whole 0 .strict =
    .narrowed none (some (.signed 64 1 Int64.maxValue)) := by decide
example : refineOffsets first 0 first 0 .strict = .conflict := by decide
example : refineOffsets last 0 last 0 .strict = .conflict := by decide
example : refineOffsets first 0 last Int64.minValue .inclusive = .same := by decide
example : refineOffsets bottom 0 bottom 0 .strict = .conflict := by decide
example : refineOffsets top 0 top 0 .strict = .conflict := by decide
example : refineOffsets a 0 top 0 .strict = .same := by decide
example : refineOffsets zero Int64.maxValue zero 0 .strict = .conflict := by decide
example : refineOffsets zero Int64.maxValue zero (-1) .inclusive = .conflict := by decide
example : refineOffsets zero Int64.maxValue zero (-1) .strict = .same := by decide
example : refineOffsets zero Int64.maxValue zero (-2) .inclusive = .same := by decide

end Blood.Prove.Stamped.Tests
