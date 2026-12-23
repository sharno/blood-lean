import Blood.Prove.Stamped.Basic
import Blood.Prove.Numeric.Widths

namespace Blood.Prove.Stamped
open Numeric

/-- The least representable value of a format. -/
def Format.lo (fmt : Format) : Int :=
  match fmt.sign with
  | .unsigned => 0
  | .signed => lowerI fmt.bits

/-- The greatest representable value of a format. -/
def Format.hi (fmt : Format) : Int :=
  match fmt.sign with
  | .unsigned => upperU fmt.bits
  | .signed => upperI fmt.bits

/-- A result representable at this stamp. -/
def Format.Fits (fmt : Format) (x : Int) : Prop := fmt.lo ≤ x ∧ x ≤ fmt.hi

/-- The usual invariant at a program point, including nonemptiness. -/
def Range.Good (r : Range) : Prop :=
  r.fmt.lo ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ r.fmt.hi

/-- Translation in exact integer arithmetic. -/
def Range.translate (r : Range) (off : Int) : Range :=
  ⟨r.fmt, r.lo + off, r.hi + off⟩

/-- Image under subtraction from a constant. -/
def Range.reflect (r : Range) (c : Int) : Range :=
  ⟨r.fmt, c - r.hi, c - r.lo⟩

/-- Image hull under a positive scale. -/
def Range.scale (r : Range) (k : Int) : Range :=
  ⟨r.fmt, r.lo * k, r.hi * k⟩

/-- Reversing the representation is lossless on integer inputs. -/
theorem encode_of_decode {s : Span} {r : Range} (decoded : s.decode = some r) :
    r.encode = s := by
  cases s <;> simp only [Span.decode, Option.some.injEq, reduceCtorEq] at decoded <;>
    first | contradiction | subst r; simp [Range.encode]

variable {r : Range} {x y : Int}

theorem Range.Good.fits (good : r.Good) (h : r.Holds x) : r.fmt.Fits x :=
  ⟨Int.le_trans good.1 h.1, Int.le_trans h.2 good.2.2⟩

theorem Range.Good.left (good : r.Good) : r.Holds r.lo := ⟨Int.le_refl _, good.2.1⟩

theorem Range.Good.right (good : r.Good) : r.Holds r.hi := ⟨good.2.1, Int.le_refl _⟩

theorem fits_u {w : UInt8} (h : Format.Fits ⟨.unsigned, w⟩ x) :
    ((UInt64.ofNat x.toNat).toNat : Int) = x := by
  change 0 ≤ x ∧ x ≤ (upperU w : Int) at h
  have max := (widths w).1
  rw [word_exact (by omega)]
  omega

theorem fits_i {w : UInt8} (h : Format.Fits ⟨.signed, w⟩ x) :
    (Int64.ofInt x).toInt = x := by
  change lowerI w ≤ x ∧ x ≤ upperI w at h
  have := widths w
  apply Int64.toInt_ofInt_of_le <;> omega

theorem decode_encode (good : r.Good) : r.encode.decode = some r := by
  have l := good.fits good.left
  have h := good.fits good.right
  rcases r with ⟨⟨f, w⟩, a, b⟩
  cases f with
  | unsigned => simp only [Range.encode, Span.decode, fits_u l, fits_u h]
  | signed => simp only [Range.encode, Span.decode, fits_i l, fits_i h]

theorem translate_holds (member : r.Holds x) (off : Int) :
    (r.translate off).Holds (x + off) := by
  simp only [Range.Holds, Range.translate] at *
  omega

theorem reflect_holds (member : r.Holds x) (c : Int) :
    (r.reflect c).Holds (c - x) := by
  simp only [Range.Holds, Range.reflect] at *
  omega

theorem scale_holds (member : r.Holds x) (nonneg : 0 ≤ y) :
    (r.scale y).Holds (x * y) :=
  ⟨Int.mul_le_mul_of_nonneg_right member.1 nonneg,
   Int.mul_le_mul_of_nonneg_right member.2 nonneg⟩

/-- An endpoint test suffices for all values of the input range. -/
theorem translate_iff (good : r.Good) (off : Int) :
    (r.translate off).Good ↔ ∀ v, r.Holds v → r.fmt.Fits (v + off) := by
  constructor
  · exact fun ok v h => ok.fits (translate_holds h off)
  · intro all
    exact ⟨(all _ good.left).1, Int.add_le_add_right good.2.1 off, (all _ good.right).2⟩

theorem reflect_iff (good : r.Good) (c : Int) :
    (r.reflect c).Good ↔ ∀ v, r.Holds v → r.fmt.Fits (c - v) := by
  constructor
  · exact fun ok v h => ok.fits (reflect_holds h c)
  · intro all
    exact ⟨(all _ good.right).1, Int.sub_le_sub_left good.2.1 c, (all _ good.left).2⟩

theorem scale_iff (good : r.Good) (nonneg : 0 ≤ y) :
    (r.scale y).Good ↔ ∀ v, r.Holds v → r.fmt.Fits (v * y) := by
  constructor
  · exact fun ok v h => ok.fits (scale_holds h nonneg)
  · intro all
    exact ⟨(all _ good.left).1, Int.mul_le_mul_of_nonneg_right good.2.1 nonneg,
      (all _ good.right).2⟩

end Blood.Prove.Stamped
