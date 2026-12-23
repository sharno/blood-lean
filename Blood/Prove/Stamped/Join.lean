import Blood.Prove.Stamped.Domain

namespace Blood.Prove.Stamped
open Numeric

/-- Hull at the wider input width. Callers establish sign agreement. -/
def hull (a b : Range) : Range :=
  ⟨⟨a.fmt.sign, if a.fmt.bits > b.fmt.bits then a.fmt.bits else b.fmt.bits⟩, min a.lo b.lo, max a.hi b.hi⟩

/-- The two integer branches in join_span. The unsigned case uses the
same width-independent hull operation as the verifier's earlier function. -/
def joinSpan : Span → Span → Option Span
  | .unsigned w l h, .unsigned v a b =>
    let joined := USpan.pack (Interval.join (USpan.mk l h).math (USpan.mk a b).math)
    some (.unsigned (if w > v then w else v) joined.lo joined.hi)
  | .signed w l h, .signed v a b =>
    some (.signed (if w > v then w else v) (if l < a then l else a) (if h > b then h else b))
  | _, _ => none

theorem widen {w v : UInt8} (le : w ≤ v) :
    upperU w ≤ upperU v ∧ upperI w ≤ upperI v ∧ lowerI v ≤ lowerI w := by
  have hw : width w ≤ width v := by
    unfold width
    rw [UInt8.le_iff_toNat_le] at le
    omega
  have whole := Nat.pow_le_pow_right (n := 2) (by decide) hw
  have frac := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le_sub_right hw 1)
  have pos := Nat.pow_pos (n := width v - 1) (show (0:Nat) < 2 by decide)
  have (n : Nat) : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := by simp
  simp only [upperU, upperI, lowerI, this]
  split <;> split <;> omega

theorem Format.wider {a b : Format} (equal : a.sign = b.sign) (width : a.bits ≤ b.bits) :
    b.lo ≤ a.lo ∧ a.hi ≤ b.hi := by
  obtain ⟨u, h, l⟩ := widen width
  simp only [Format.lo, Format.hi, equal]
  cases b.sign <;> simp <;> omega

variable {a b c : Range} {s t u : Span} {x : Int}

theorem hull_good (same : a.fmt.sign = b.fmt.sign) (left : a.Good) (right : b.Good) :
    (hull a b).Good := by
  have wide : a.fmt.bits ≤ (hull a b).fmt.bits ∧ b.fmt.bits ≤ (hull a b).fmt.bits := by
    simp only [hull, gt_iff_lt, UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le]
    split <;> omega
  obtain ⟨aWide, bWide⟩ := wide
  have first := Format.wider (a := a.fmt) (b := (hull a b).fmt) rfl aWide
  have second := Format.wider (a := b.fmt) (b := (hull a b).fmt) same.symm bWide
  change (hull a b).fmt.lo ≤ min a.lo b.lo ∧ min a.lo b.lo ≤ max a.hi b.hi ∧
    max a.hi b.hi ≤ (hull a b).fmt.hi
  unfold Range.Good at *
  omega

theorem hull_left (member : a.Holds x) : (hull a b).Holds x := by
  simp only [Range.Holds, hull] at *
  omega

theorem hull_right (member : b.Holds x) : (hull a b).Holds x := by
  simp only [Range.Holds, hull] at *
  omega

/-- Leastness concerns values. A wider stamp with the same endpoints
represents the same set of integers. -/
theorem hull_least (ga : a.Good) (gb : b.Good)
    (left : ∀ y, a.Holds y → c.Holds y) (right : ∀ y, b.Holds y → c.Holds y)
    (member : (hull a b).Holds x) : c.Holds x := by
  have al := left _ ga.left
  have bl := right _ gb.left
  have ah := left _ ga.right
  have bh := right _ gb.right
  simp only [Range.Holds, hull] at *
  omega

private theorem unsigned_join (w v : UInt8) (l h a b : UInt64) :
    (joinSpan (.unsigned w l h) (.unsigned v a b)).bind Span.decode =
      some (hull ⟨⟨.unsigned, w⟩, l.toNat, h.toNat⟩ ⟨⟨.unsigned, v⟩, a.toNat, b.toNat⟩) := by
  simp only [joinSpan, Interval.join, USpan.math, USpan.pack, Option.bind_some,
    Span.decode, hull]
  by_cases first : l.toNat < a.toNat <;> by_cases last : h.toNat > b.toNat <;>
    simp only [first, last, ↓reduceIte, UInt64.ofNat_toNat, Option.some.injEq,
      Range.mk.injEq, true_and] <;> omega

private theorem signed_join (w v : UInt8) (l h a b : Int64) :
    (joinSpan (.signed w l h) (.signed v a b)).bind Span.decode =
      some (hull ⟨⟨.signed, w⟩, l.toInt, h.toInt⟩ ⟨⟨.signed, v⟩, a.toInt, b.toInt⟩) := by
  simp only [joinSpan, Option.bind_some, gt_iff_lt, Int64.lt_iff_toInt_lt,
    Span.decode, hull, Option.some.injEq, Range.mk.injEq, true_and]
  by_cases first : l.toInt < a.toInt <;> by_cases last : b.toInt < h.toInt <;>
    simp only [first, last, ↓reduceIte] <;> omega

theorem join_exact (left : s.decode = some a) (right : t.decode = some b) :
    (joinSpan s t).bind Span.decode =
      if a.fmt.sign = b.fmt.sign then some (hull a b) else none := by
  cases s <;> cases t <;> simp only [Span.decode, Option.some.injEq, reduceCtorEq] at left right
  · subst a; subst b; exact unsigned_join ..
  · subst a; subst b; rfl
  · subst a; subst b; rfl
  · subst a; subst b; exact signed_join ..

theorem join_available (left : s.decode = some a) (right : t.decode = some b) :
    (joinSpan s t).isSome ↔ a.fmt.sign = b.fmt.sign := by
  cases s <;> cases t <;> simp only [Span.decode, Option.some.injEq, reduceCtorEq] at left right <;>
    subst a <;> subst b <;> simp [joinSpan]

end Blood.Prove.Stamped
