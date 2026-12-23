import Blood.Prove.Stamped.Domain

namespace Blood.Prove.Stamped
open Numeric

/-- Same family and same width, with no equivalence between floats. -/
def sameIntFamily : Span → Span → Bool
  | .unsigned w .., .unsigned v .. | .signed w .., .signed v .. => w == v
  | _, _ => false

/-- Translate each endpoint with saturation. -/
def shiftSpan (s : Span) (off : Int64) : Span :=
  match s with
  | .unsigned w lo hi => .unsigned w (shiftU lo off w) (shiftU hi off w)
  | .signed w lo hi => .signed w (shiftI lo off w) (shiftI hi off w)
  | .float32 .. | .float64 .. => s

/-- An offset outside the unsigned range is rejected before subtracting it. -/
def wrapU (w : UInt8) (lo hi : UInt64) (off : Int64) : Bool :=
  if off ≥ 0 then
    let cap := UInt64.ofNat (upperU w)
    let k := off.toUInt64
    decide (k > cap) || decide (hi > cap - k)
  else decide (lo < 0 - off.toUInt64)

/-- The special branch for the most negative word avoids computing its
positive magnitude in a signed register. -/
def wrapI (w : UInt8) (lo hi off : Int64) : Bool :=
  if off ≥ 0 then decide (hi > Int64.ofInt (upperI w) - off)
  else if off = Int64.minValue then decide (w < 64) || decide (lo < 0)
  else decide (lo < Int64.ofInt (lowerI w) - off)

/-- Does either endpoint leave the integer type? -/
def moveWraps (s : Span) (off : Int64) : Bool :=
  match s with
  | .unsigned w lo hi => wrapU w lo hi off
  | .signed w lo hi => wrapI w lo hi off
  | .float32 .. | .float64 .. => false

/-- The float identity case is accepted only for offset zero. -/
def shiftExact (s : Span) (off : Int64) : Option Span :=
  if off = 0 then some s
  else if s.decode.isNone || moveWraps s off then none else some (shiftSpan s off)

variable {s t : Span} {r q : Range} {w : UInt8} {off : Int64}

theorem family_exact (left : s.decode = some r) (right : t.decode = some q) :
    sameIntFamily s t = true ↔ r.fmt = q.fmt := by
  cases s <;> cases t <;> simp only [Span.decode, Option.some.injEq, reduceCtorEq] at left right <;>
    first | contradiction | subst r; subst q; simp [sameIntFamily]

theorem wrapU_exact {lo hi : UInt64} (good : Range.Good ⟨⟨.unsigned, w⟩, lo.toNat, hi.toNat⟩) :
    wrapU w lo hi off = false ↔
      0 ≤ (lo.toNat : Int) + off.toInt ∧ (hi.toNat : Int) + off.toInt ≤ upperU w := by
  simp only [Range.Good, Format.lo, Format.hi] at good
  unfold wrapU
  split
  · rename_i pos
    have positive : 0 ≤ off.toInt := Int64.le_iff_toInt_le.mp pos
    have mag := positive_repr positive
    by_cases inside : off.toUInt64 ≤ UInt64.ofNat (upperU w)
    · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt,
        UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ inside, upperU_exact, mag]
      omega
    · simp only [UInt64.le_iff_toNat_le, upperU_exact, mag] at inside
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt,
        upperU_exact, mag]
      omega
  · rename_i neg
    have less : off.toInt < 0 := by
      rw [ge_iff_le, Int64.le_iff_toInt_le, Int64.toInt_zero] at neg
      omega
    rw [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, negative_repr less]
    omega

theorem max_minus {o : Int64} (w : UInt8) (pos : o ≥ 0) :
    Fits ((Int64.ofInt (upperI w)).toInt - o.toInt) := by
  rw [upperI_exact]
  have := widths w
  have bounds := fits_word o
  have ge : 0 ≤ o.toInt := Int64.le_iff_toInt_le.mp pos
  unfold Fits at *
  omega

theorem min_minus {o : Int64} (w : UInt8) (neg : ¬o ≥ 0) (notMin : o ≠ Int64.minValue) :
    Fits ((Int64.ofInt (lowerI w)).toInt - o.toInt) := by
  rw [lowerI_exact]
  have := widths w
  have bounds := fits_word o
  simp only [ge_iff_le, Int64.le_iff_toInt_le, Int64.toInt_zero, ne_eq,
    ← Int64.toInt_inj, Int64.toInt_minValue] at neg notMin
  unfold Fits at *
  omega

private theorem min_case (w : UInt8) :
    (w < 64 → upperI w - 2^63 < lowerI w) ∧
    (¬w < 64 → lowerI w = -(2^63)) := by
  have cases : ∀ i : Fin 256,
      let v := UInt8.ofFin i
      (v < 64 → upperI v - 2^63 < lowerI v) ∧
      (¬v < 64 → lowerI v = -(2^63)) := by decide +kernel
  simpa only [UInt8.ofFin_toFin] using cases w.toFin

theorem wrapI_exact {lo hi : Int64} (good : Range.Good ⟨⟨.signed, w⟩, lo.toInt, hi.toInt⟩) :
    wrapI w lo hi off = false ↔
      lowerI w ≤ lo.toInt + off.toInt ∧ hi.toInt + off.toInt ≤ upperI w := by
  simp only [Range.Good, Format.lo, Format.hi] at good
  unfold wrapI
  split
  · rename_i pos
    rw [decide_eq_false_iff_not, gt_iff_lt, Int64.lt_iff_toInt_lt, Int64.toInt_sub,
      fits_bmod (max_minus w pos), upperI_exact]
    have ge : 0 ≤ off.toInt := Int64.le_iff_toInt_le.mp pos
    omega
  · rename_i neg
    split
    · rename_i eq
      rw [eq, Int64.toInt_minValue, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        decide_eq_false_iff_not, Int64.lt_iff_toInt_lt, Int64.toInt_zero]
      by_cases small : w < 64
      · have := (min_case w).1 small
        simp [small]
        omega
      · have := (min_case w).2 small
        simp [small]
        omega
    · rename_i notMin
      rw [decide_eq_false_iff_not, Int64.lt_iff_toInt_lt, Int64.toInt_sub,
        fits_bmod (min_minus w neg notMin), lowerI_exact]
      rw [ge_iff_le, Int64.le_iff_toInt_le, Int64.toInt_zero] at neg
      omega

theorem move_exact (decoded : s.decode = some r) (good : r.Good) :
    moveWraps s off = false ↔ (r.translate off.toInt).Good := by
  have ordered := good.2.1
  have ok := Int.add_le_add_right ordered off.toInt
  simp only [Range.Good, Range.translate, ok, true_and]
  cases s <;> simp only [Span.decode, Option.some.injEq, reduceCtorEq] at decoded
  · subst r
    exact wrapU_exact good
  · subst r
    exact wrapI_exact good

end Blood.Prove.Stamped
