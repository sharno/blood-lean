import Tests.Kernel.Install
import Blood.Prove.Signed.Multiply
import Blood.Prove.Signed.Divide

namespace Blood.Prove.Numeric.Kernel.Signed
open Blood.Surface.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private def pair : Context := [("a", .sint), ("b", .sint)]

/-- The two-word clamping function. -/
def sat : Procedure :=
  ⟨⟨"sat_add_i", pair, .sint⟩, fun f => some (satAddI f.1 f.2.1)⟩

/-- Comparison of the three sign bits after subtraction. -/
def wraps : Procedure :=
  ⟨⟨"sub_wraps", [("a", .sint), ("b", .sint), ("out", .sint)], .bool⟩, fun f =>
    some (subWraps f.1 f.2.1 f.2.2.1)⟩

private def checked (name : String) (model : Int64 → Int64 → Option Int64) : Procedure :=
  ⟨⟨name, pair, .maybe .sint⟩, fun f => some (model f.1 f.2.1)⟩

/-- The checked addition routine. -/
def add := checked "add_i64" checkedAdd

/-- The checked subtraction routine, which calls sub_wraps. -/
def sub := checked "sub_i64" checkedSub

theorem sat_link : link [] (excerpt kernel 187 187) = some [sat] := by
  refine install (fun f =>
    let a := f.1
    let b := f.2.1
    let s := a + b
    (if decide (b ≥ 0) then some (decide (s < a)) else some false).bind fun hi =>
      if hi then some Int64.maxValue else
        (if decide (b < 0) then some (decide (s > a)) else some false).bind fun lo =>
          if lo then some Int64.minValue else some s) (by rw [read, read_range 187 187 (by decide)]; rfl) ?_
  rintro ⟨a, b, _⟩
  simp only [and_then, sat, satAddI]
  split <;> first | rfl | split <;> rfl

theorem wraps_link : link [sat] (excerpt kernel 188 188) = some [wraps, sat] := by
  refine install (fun f =>
    let a := f.1
    let b := f.2.1
    let out := f.2.2.1
    if decide (a ≥ 0) != decide (b ≥ 0) then some (decide (a ≥ 0) != decide (out ≥ 0))
    else some false) (by rw [read, read_range 188 188 (by decide)]; rfl) ?_
  rintro ⟨a, b, out, _⟩
  simp only [wraps, subWraps]
  cases (decide (a ≥ 0) != decide (b ≥ 0)) <;> rfl

theorem add_link : link [wraps, sat] (excerpt kernel 189 189) = some [add, wraps, sat] := by
  refine install (fun f =>
    let a := f.1
    let b := f.2.1
    let s := a + b
    (if decide (a ≥ 0) == decide (b ≥ 0) then
      some (decide (s ≥ 0) != decide (a ≥ 0)) else some false).bind fun reject =>
        if reject then some none else some (some s)) (by rw [read, read_range 189 189 (by decide)]; rfl) ?_
  rintro ⟨a, b, _⟩
  simp only [and_then, add, checked, checkedAdd]
  split <;> rfl

theorem sub_link : link [add, wraps, sat] (excerpt kernel 190 190) =
    some [sub, add, wraps, sat] := by
  refine install (fun f =>
    let a := f.1
    let b := f.2.1
    let d := a - b
    if subWraps a b d then some none else some (some d)) (by rw [read, read_range 190 190 (by decide)]; rfl) ?_
  rintro ⟨a, b, _⟩
  simp only [sub, checked, checkedSub]
  split <;> rfl

end Blood.Prove.Numeric.Kernel.Signed
