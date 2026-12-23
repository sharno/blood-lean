import Blood.Prove.Stamped.Move

namespace Blood.Prove.Stamped
open Numeric

variable {s out : Span} {r : Range} {off : Int64}

/-- When the exact image fits, neither saturating addition nor the
narrower clamp changes an endpoint. -/
theorem shift_unsaturated (decoded : s.decode = some r) (fits : (r.translate off.toInt).Good) :
    (shiftSpan s off).decode = some (r.translate off.toInt) := by
  cases s <;> simp only [Span.decode, Option.some.injEq, reduceCtorEq] at decoded
  · subst r
    simp only [Range.translate, Range.Good, Format.lo, Format.hi] at fits
    simp only [shiftSpan, Span.decode, shiftU_exact, Option.some.injEq, Range.translate,
      Range.mk.injEq, true_and]
    omega
  · subst r
    simp only [Range.translate, Range.Good, Format.lo, Format.hi] at fits
    simp only [shiftSpan, Span.decode, shiftI_exact, Option.some.injEq, Range.translate,
      Range.mk.injEq, true_and]
    omega

private theorem shifted (decoded : s.decode = some r) (good : r.Good) :
    shiftExact s off = some out ↔
      (r.translate off.toInt).Good ∧ out.decode = some (r.translate off.toInt) := by
  unfold shiftExact
  split
  · rename_i zero
    have id : r.translate off.toInt = r := by simp [Range.translate, zero]
    rw [id, and_iff_right good, Option.some.injEq]
    exact ⟨fun eq => eq ▸ decoded, fun eq => (encode_of_decode decoded).symm.trans
      (encode_of_decode eq)⟩
  · rw [decoded, Option.isNone_some, Bool.false_or]
    cases h : moveWraps s off with
    | true =>
      rw [← move_exact decoded good, h]
      simp
    | false =>
      have ok := (move_exact decoded good).mp h
      have value := shift_unsaturated decoded ok
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, and_iff_right ok]
      exact ⟨fun eq => eq ▸ value, fun eq => (encode_of_decode value).symm.trans
        (encode_of_decode eq)⟩

/-- The implementation answers exactly for every representable translation,
and its integer result is the actual translated interval. -/
theorem shift_exact (decoded : s.decode = some r) (good : r.Good) :
    shiftExact s off = some out ↔
      (∀ x, r.Holds x → r.fmt.Fits (x + off.toInt)) ∧
        out.decode = some (r.translate off.toInt) := by
  rw [shifted decoded good, translate_iff good]

/-- Rejecting a valid integer span requires a concrete endpoint witness. -/
theorem shift_failure (decoded : s.decode = some r) (good : r.Good) :
    shiftExact s off = none ↔
      ¬r.fmt.Fits (r.lo + off.toInt) ∨ ¬r.fmt.Fits (r.hi + off.toInt) := by
  have available : (shiftExact s off).isSome ↔ (r.translate off.toInt).Good := by
    rw [Option.isSome_iff_exists]
    constructor
    · rintro ⟨out, eq⟩
      exact ((shifted decoded good).mp eq).1
    · exact fun ok => ⟨_, (shifted decoded good).mpr ⟨ok, decode_encode ok⟩⟩
  rw [← Option.not_isSome_iff_eq_none, available]
  have order := good.2.1
  simp only [Range.translate, Range.Good, Format.Fits]
  omega

theorem float_shift (floating : s.decode = none) :
    shiftExact s off = (if off = 0 then some s else none) := by
  simp [shiftExact, floating]

end Blood.Prove.Stamped
