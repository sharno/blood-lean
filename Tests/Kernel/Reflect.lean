import Tests.Kernel.Scale
import Blood.Prove.Stamped.Reflect

namespace Blood.Prove.Numeric.Kernel.Tagged
open Blood.Surface.Tests Stamped

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

private def reflectUnsigned (w : UInt8) (lo hi : UInt64) (c : Int64) :=
  let top := c.toUInt64
  let cap := UInt64.ofNat (upperU w)
  let nonneg := if decide (c ≥ 0) then some (decide (top ≤ cap)) else some false
  (nonneg.bind fun ok => if ok then some (decide (hi ≤ top)) else some false).bind fun valid =>
    if valid then
      (buildTriple Span.unsigned (some w) (subtract top hi) (subtract top lo)).bind fun span =>
        some (some span)
    else some none

private def reflectSigned (w : UInt8) (lo hi c : Int64) :=
  let a := c - hi
  let b := c - lo
  let wraps := if subWraps c hi a then some true else some (subWraps c lo b)
  let below := wraps.bind fun bad =>
    if bad then some true else some (decide (a < Int64.ofInt (lowerI w)))
  (below.bind fun bad =>
    if bad then some true else some (decide (b > Int64.ofInt (upperI w)))).bind fun bad =>
      if bad then some none else some (some (Span.signed w a b))

private def reflectBody (c : Int64) : Span → Option (Option Span)
  | .unsigned w lo hi => reflectUnsigned w lo hi c
  | .signed w lo hi => reflectSigned w lo hi c
  | .float32 .. | .float64 .. => some none

private theorem unsigned_reflect (w : UInt8) (lo hi : UInt64) (c : Int64) :
    reflectUnsigned w lo hi c = reflectU w lo hi c := by
  simp only [reflectUnsigned, and_then]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, Int64.le_iff_toInt_le,
    Int64.toInt_zero, UInt64.le_iff_toNat_le, upperU_exact, and_assoc, reflectU]
  split
  · cases subtract c.toUInt64 hi <;> cases subtract c.toUInt64 lo <;> rfl
  · rfl

private theorem signed_reflect (w : UInt8) (lo hi c : Int64) :
    reflectSigned w lo hi c = some (signedPair w (checkedSub c hi) (checkedSub c lo)) := by
  simp only [reflectSigned, or_else, checkedSub]
  cases subWraps c hi (c-hi) <;> cases subWraps c lo (c-lo) <;> try rfl
  simp only [Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte,
    gt_iff_lt, Int64.lt_iff_toInt_lt, upperI_exact, lowerI_exact, signedPair]
  split <;> split <;> first | rfl | omega

/-- Reflection delegates signed overflow tests to the preceding sub_wraps. -/
def reflect : Procedure :=
  ⟨⟨"reflect_span", [("c", .sint), ("s", .tagged)], .maybe .tagged⟩,
    fun f => reflectSpan f.1 f.2.1⟩

private def inputs := [Signed.wraps, Widths.unsigned, Widths.minimum, Widths.maximum]

theorem reflect_link : link inputs (excerpt kernel 311 325) = some (reflect :: inputs) := by
  refine install (fun f => reflectBody f.1 f.2.1) ?_ ?_
  · rw [read, read_range 311 325 (by decide)]
    refine function_eq (by decide +kernel) ?_
    rintro ⟨c, s, _⟩
    cases s <;> kernel_rfl
  · rintro ⟨c, s, _⟩
    cases s with
    | unsigned => exact unsigned_reflect ..
    | signed => exact signed_reflect ..
    | float32 | float64 => rfl

end Blood.Prove.Numeric.Kernel.Tagged
