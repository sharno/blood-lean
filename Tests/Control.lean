import Tests.Kernel.ScaleFacts

namespace Blood.Prove.Numeric.Control.Tests
open Blood.Surface.Tests Kernel.Scales

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Manifest independent of dependency order. This compares the list
of parsed definitions with all the entries proved in the closed library. -/
def expected : List String :=
  (sites ++ payloadSites ++ imperativeSites).map (·.name) ++
    ["signed_mul_span", "affine_u_mul_sub_exact", "affine_u_mul_add_exact"]

theorem linked : ∃ fs, Kernel.Scales.module.load = some fs ∧
    (fs.map (·.header.name)).Perm expected := by
  refine ⟨_, exact_library, ?_⟩
  decide +kernel

theorem count : library.length = 49 := rfl

private def signature : Header := ⟨"f", [("x", .sint)], .sint⟩

private def readCode (src : String) :=
  read [] signature ("pub fn f(x: i64) -> i64 { " ++ src ++ " }")

private def eval (src : String) (x : Int64) : Option Int64 :=
  (readCode src).bind fun body => body (x, ())

example : eval "let y = x; if x > 0 { y = 2 }; y" 4 = some 2 := by decide +kernel
example : eval "let y = x; if x > 0 { y = 2 }; y" (-3) = some (-3) := by decide +kernel
example : eval "let y = x; if x > 0 { let y = x; y = 2 }; y" 4 = some 4 := by decide +kernel
example : eval "let y = x; if x > 0 { let a = x; y = a + 1 }; y" 4 = some 5 := by decide +kernel
example : eval "let y = x; if true { y = y + 1; y = y * 2 }; y" 4 = some 10 := by decide +kernel
example : eval "if x > 0 { return x } 1i64 / x" 4 = some 4 := by decide +kernel
example : eval "if x > 0 { return x } 1i64 / x" 0 = none := by decide +kernel
example : eval "let a: i64 = if x > 1 { return 7 } else { 2 }; a + 1" 2 =
    some 7 := by decide +kernel
example : eval "let a: i64 = if x > 1 { return 7 } else { 2 }; a + 1" 0 =
    some 3 := by decide +kernel
example : eval "if Option<i64>.Some(x) is .Some(v) && v > 1 { return v } 0" 5 =
    some 5 := by decide +kernel
example : eval "if Option<i64>.None is .Some(v) && 1i64 / v > 1 { return v } 0" 5 =
    some 0 := by decide +kernel

example : (readCode "let a = x; if false { a = true }; a").isSome = false := by decide +kernel
example : (readCode "if false { unknown = x }; x").isSome = false := by decide +kernel
example : (readCode "if true { let a = x; a = 1 }; a").isSome = false := by decide +kernel
example : (readCode "if x > 0 { x = 1 }").isSome = false := by decide +kernel
example : (readCode "let a: i64 = if x > 1 { return true } else { 2 }; a").isSome =
    false := by decide +kernel
example : (readCode "if Option<i64>.None is .Some(v) { return v } v").isSome =
    false := by decide +kernel
example : (readCode "if false { return true } x").isSome = false := by decide +kernel

end Blood.Prove.Numeric.Control.Tests
