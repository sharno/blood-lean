import Tests.Kernel.Verdicts
import Blood.Prove.Numeric.Control.Link

namespace Blood.Prove.Numeric.Control.Tests
open Blood.Surface.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Source for the five local-update functions. -/
def updates : List String := imperativeSites.map (fun s => excerpt kernel s.first s.last)

/-- A closed module with no primitive implementations of source functions. -/
def all : Module :=
  ⟨Kernel.Verdicts.declarations, productSource :: updates ++
    [excerpt kernel 631 647, excerpt kernel 726 748]⟩

/-- Resolve every call, type-check all paths and check the public names
against the input manifest. This is separate from semantic correctness. -/
theorem linked : all.load.map (fun fs => fs.reverse.map (·.header.name)) =
    some ((sites ++ directSites).map Site.name ++ ["signed_mul_span"] ++
       imperativeSites.map Site.name ++ ["tighten_scaled", "check_mul_nowrap"]) := by
  rw [all, Module.load, Kernel.Verdicts.exact_library, Option.bind_some]
  decide +kernel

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
