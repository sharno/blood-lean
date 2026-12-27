import Blood.Prove.Stamped.Offset
import Blood.Prove.Stamped.Dispatch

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
example : refineOffsets zero Int64.maxValue zero (-1) .strict = .conflict := by decide
example : refineOffsets zero Int64.maxValue zero (-2) .inclusive = .conflict := by decide

private def positives := Span.signed 64 0 Int64.maxValue
private def short := Span.signed 8 3 90
private def other := Span.signed 16 0 41

example : forwardI positives 3 top Int64.maxValue =
    some (.narrowed (some (.signed 64 0 6148914691236517204)) none) := by decide
example : forwardI positives 2 top Int64.maxValue = some .same := by decide
example : backwardI positives 2 top Int64.minValue = some .conflict := by decide
example : backwardI positives 2 top (-Int64.maxValue) =
    some (.narrowed (some top) none) := by decide
example : forwardI short 3 other (-4) =
    some (.narrowed (some (.signed 8 3 12)) (some (.signed 16 13 41))) := by decide
example : backwardI short 3 other (-4) = some .same := by decide
example : forwardI short 1 other (-100) = some .same := by decide
example : forwardI short 3 other (-42) = some .conflict := by decide
example : backwardI (.signed 8 1 18) 3 (.signed 8 5 90) (-4) =
    some (.narrowed (some (.signed 8 3 18)) (some (.signed 8 5 50))) := by decide

private def allUnsigned := Span.unsigned 64 0 0xffffffffffffffff

example : refineScaled allUnsigned 3 last 1 Int64.maxValue =
    some (.narrowed (some (.unsigned 64 0 0x7fffffffffffffff)) none) := by decide
example : refineScaled last 1 allUnsigned 3 Int64.minValue =
    some (.narrowed none (some (.unsigned 64 0x8000000000000000 0xffffffffffffffff))) := by decide
example : refineScaled allUnsigned 2 last 2 Int64.minValue = some .same := by decide
example : refineScaled (.unsigned 8 5 90) 1 (.unsigned 8 1 18) 3 (-4) =
    some (.narrowed (some (.unsigned 8 5 50)) (some (.unsigned 8 3 18))) := by decide
example : refineScaled (.unsigned 8 1 18) 3 (.unsigned 16 0 41) 1 (-4) =
    some (.narrowed (some (.unsigned 8 1 12)) (some (.unsigned 16 7 41))) := by decide
example : refineScaled (.unsigned 16 0 41) 1 (.unsigned 8 1 18) 3 (-4) =
    some .same := by decide
example : refineScaled (.unsigned 8 1 18) 3 (.unsigned 16 0 41) 1 (-42) =
    some .conflict := by decide
example : refineScaled positives 3 top 1 Int64.maxValue =
    some (.narrowed (some (.signed 64 0 6148914691236517204)) none) := by decide
example : refineScaled top 1 positives 2 Int64.minValue = some .conflict := by decide
example : refineScaled positives 2 allUnsigned 1 0 = some .same := by decide
example : refineScaled allUnsigned 1 positives 2 0 = some .same := by decide

end Blood.Prove.Stamped.Tests
