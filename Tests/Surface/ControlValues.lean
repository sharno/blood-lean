import Blood.Surface.Parse
import Blood.Surface.Calls

namespace Blood.Surface.Tests

private def assignment (source : String) : Option Expr :=
  (parse ("priv fn test() { x = get() ?? break" ++ source ++ " }")).map Function.body

private def getValue := Expr.call (.var "get") .nil
private def missing := Expr.call (.var "missing") .nil

/-- A same-line fallback is part of the break, never an unconditional call. -/
example : assignment " missing()" = some (.assign "x" (.orBreak getValue missing)) ∧
    (assignment " missing()").map Expr.calls = some ["get", "missing"] := by decide +kernel

/-- A line comment, newline or semicolon ends the break with no operand. -/
example : let separate := some (Expr.sequence (.assign "x" (.orBreak getValue .skip)) missing)
    assignment "\nmissing()" = separate ∧ assignment "; missing()" = separate ∧
    assignment " // no value\nmissing()" = separate ∧
    assignment "" = some (.assign "x" (.orBreak getValue .skip)) := by decide +kernel

/-- The same control-value rule holds for a plain return. -/
example : (parse "priv fn test() { return\nmissing() }").map Function.body =
    some (.sequence (.leave .skip) missing) := by decide +kernel

end Blood.Surface.Tests
