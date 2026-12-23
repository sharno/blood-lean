import Tests.Kernel.Patterns
import Blood.Prove.Stamped.Shift

namespace Blood.Prove.Numeric.Kernel.Tagged
open Blood.Surface.Tests Stamped

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

/-- Signature including the two distinct input stamps. -/
def family : Procedure :=
  ⟨⟨"same_int_family", [("a", .tagged), ("b", .tagged)], .bool⟩,
    fun f => some (sameIntFamily f.1 f.2.1)⟩

theorem family_link : link [] (excerpt kernel 226 232) = some [family] := by
  apply link_eq
  rw [read, read_range 226 232 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨a, b, _⟩
  cases a <;> cases b <;> kernel_rfl

private def offset (name : String) (result : Kind) : Header :=
  ⟨name, [("s", .tagged), ("off", .sint)], result⟩

/-- Apply the previously verified saturating endpoint functions. -/
def shift : Procedure :=
  ⟨offset "shift_span" .tagged, fun f => some (shiftSpan f.1 f.2.1)⟩

theorem shift_link : link [Widths.signedShift, Widths.unsignedShift] (excerpt kernel 246 252) =
    some [shift, Widths.signedShift, Widths.unsignedShift] := by
  apply link_eq
  rw [read, read_range 246 252 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨s, off, _⟩
  cases s <;> kernel_rfl

private def checkU (w : UInt8) (lo hi : UInt64) (off : Int64) : Option Bool :=
  let cap := UInt64.ofNat (upperU w)
  if decide (off ≥ 0) then
    if decide (off.toUInt64 > cap) then some true
    else (subtract cap off.toUInt64).bind fun lim => some (decide (hi > lim))
  else some (decide (lo < 0 - off.toUInt64))

private def checkI (w : UInt8) (lo hi off : Int64) : Option Bool :=
  if decide (off ≥ 0) then
    (represent ((Int64.ofInt (upperI w)).toInt - off.toInt)).bind fun lim =>
      some (decide (hi > lim))
  else if decide (off = Int64.minValue) then
    if decide (w < 64) then some true else some (decide (lo < 0))
  else
    (represent ((Int64.ofInt (lowerI w)).toInt - off.toInt)).bind fun lim =>
      some (decide (lo < lim))

private def testMove (span : Span) (off : Int64) : Option Bool :=
  match span with
  | .unsigned w lo hi => checkU w lo hi off
  | .signed w lo hi => checkI w lo hi off
  | .float32 .. | .float64 .. => some false

/-- The wrap check returns a boolean even when the offset does not fit. -/
def wraps : Procedure :=
  ⟨offset "move_wraps" .bool, fun f => some (moveWraps f.1 f.2.1)⟩

private theorem checkedU (w : UInt8) (lo hi : UInt64) (off : Int64) :
    checkU w lo hi off = some (wrapU w lo hi off) := by
  simp only [checkU, wrapU, decide_eq_true_eq]
  split
  · split
    · rename_i gt
      rw [decide_eq_true gt, Bool.true_or]
    · rename_i notGt
      have h : off.toUInt64 ≤ UInt64.ofNat (upperU w) := by
        rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at notGt
        exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt notGt)
      rw [decide_eq_false notGt, Bool.false_or, subtract_ok h]
      rfl
  · rfl

private theorem checkedDifference (x y : Int64) (fits : Fits (x.toInt - y.toInt)) :
    represent (x.toInt - y.toInt) = some (x - y) := by
  rw [represent_some, Int64.toInt_sub, fits_bmod fits]

private theorem checkedI (w : UInt8) (lo hi off : Int64) :
    checkI w lo hi off = some (wrapI w lo hi off) := by
  simp only [checkI, wrapI, decide_eq_true_eq]
  split
  · rename_i pos
    rw [checkedDifference _ _ (max_minus w pos)]
    rfl
  · rename_i neg
    split
    · split
      · rename_i lt
        rw [decide_eq_true lt, Bool.true_or]
      · rename_i nlt
        rw [decide_eq_false nlt, Bool.false_or]
    · rename_i ne
      rw [checkedDifference _ _ (min_minus w neg ne)]
      rfl

theorem wraps_link : link [Widths.unsigned, Widths.minimum, Widths.maximum]
    (excerpt kernel 255 271) = some [wraps, Widths.unsigned, Widths.minimum, Widths.maximum] := by
  refine install (fun f => testMove f.1 f.2.1) ?_ ?_
  · rw [read, read_range 255 271 (by decide)]
    refine function_eq (by decide +kernel) ?_
    rintro ⟨s, off, _⟩
    cases s <;> kernel_rfl
  · rintro ⟨s, off, _⟩
    cases s with
    | unsigned => exact checkedU ..
    | signed => exact checkedI ..
    | float32 | float64 => rfl

/-- Try an exact translation, preserving a deliberate rejection. -/
def translate : Procedure :=
  ⟨offset "shift_span_exact" (.maybe .tagged), fun f => some (shiftExact f.1 f.2.1)⟩

private def guarded (s : Span) (off : Int64) : Option (Option Span) :=
  if decide (off = 0) then some (some s)
  else (if s.decode.isNone then some true else some (moveWraps s off)).bind fun reject =>
      if reject then some none else some (some (shiftSpan s off))

theorem translate_link : link [wraps, shift] (excerpt kernel 274 277) =
    some [translate, wraps, shift] := by
  refine install (fun f => guarded f.1 f.2.1) ?_ ?_
  · rw [read, read_range 274 277 (by decide)]
    refine function_eq (by decide +kernel) ?_
    rintro ⟨s, off, _⟩
    cases s <;> kernel_rfl
  · rintro ⟨s, off, _⟩
    simp only [guarded, translate, shiftExact, decide_eq_true_eq, or_else]
    split <;> first | rfl | split <;> rfl

end Blood.Prove.Numeric.Kernel.Tagged
