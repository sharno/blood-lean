import Blood.Prove.Numeric.Elab
import Tests.Surface

namespace Blood.Prove.Numeric.Tests
open Blood.Surface.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- The exact sections of kernel.blood in dependency order. -/
def sources : List String := sites.map (fun s => excerpt kernel s.first s.last)

/-- No stubs or model functions are installed for this check. -/
theorem linked : (build sources).map (fun fs => fs.reverse.map (·.header.name)) =
    some (sites.map Site.name) := by decide +kernel

private def accepted (body : String) :=
  (build ["pub fn f(x: i64) -> i64 { " ++ body ++ " }"]).isSome

-- A body which is never selected must still have the expected result type.
example : accepted "if true { x } else { 1u64 }" = false := by decide +kernel
example : accepted "let a: bool = 0; x" = false := by decide +kernel
example : accepted "x + 1u64" = false := by decide +kernel
example : accepted "x + missing" = false := by decide +kernel
example : accepted "9223372036854775808i64" = false := by decide +kernel
example : accepted "f(x)" = false := by decide +kernel
example : accepted "x.wrapping_sub(2)" = true := by decide +kernel
example : accepted "let y = x; y" = true := by decide +kernel
example : accepted "let y = if true { return x } x; y" = false := by decide +kernel

private def choose (arms : String) :=
  (build ["pub fn f(k: BoundKind) -> bool { match k { " ++ arms ++ " } }"]).isSome

example : choose "BoundKind.Strict => true" = false := by decide +kernel
example : choose "BoundKind.Strict => true, BoundKind.Strict => false" = false := by decide +kernel
example : choose "BoundKind.Strict => true, BoundKind.Inclusive => false" = true := by decide +kernel
example : choose "BoundKind.Inclusive => false, BoundKind.Strict => true" = true := by decide +kernel

private def double (expression : String) (x : Int64) : Option (Option Int64) := do
  let body ← read [] ⟨"f", [("x", .sint)], .maybe .sint⟩
    ("pub fn f(x: i64) -> Option<i64> { " ++ expression ++ " }")
  body (x, ())

-- A source rejection is an answer. A checked primitive trap is not.
example : double "Option<i64>.None" 0 = some none := by decide +kernel
example : double "Option<i64>.Some(x + x)" Int64.maxValue = none := by decide +kernel
example : double "Option<i64>.Some(x.wrapping_add(x))" Int64.maxValue = some (some (-2)) :=
  by decide +kernel
example : double "Option<i64>.Some(x / -1)" Int64.minValue = none := by decide +kernel

private def safe : String :=
  "if x == 0 || 12i64 / x > 2 { Option<i64>.None } else { Option<i64>.Some(x) }"

example : double safe 0 = some none := by decide +kernel
example : double safe 3 = some none := by decide +kernel
example : double safe 6 = some (some 6) := by decide +kernel

end Blood.Prove.Numeric.Tests
