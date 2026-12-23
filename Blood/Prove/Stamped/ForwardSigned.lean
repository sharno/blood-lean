import Blood.Prove.Stamped.Wide

namespace Blood.Prove.Stamped
open Numeric

/-- A positive overflow of the signed sum still fits in a u64. Blood
adds and divides in the wider nonnegative range before converting back. -/
def rawReach (h c k : Int64) : Option (Option Int64) :=
  match checkedAdd h c with
  | some sum => some (floorDivPos sum k)
  | none =>
    if 0 ≤ h ∧ 0 < c then do
      let sum ← narrow (h.toUInt64.toNat + c.toUInt64.toNat)
      let z ← divide sum k.toUInt64
      return some z.toInt64
    else some none

/-- Intersect the computed upper bound with the left width. -/
def clipReach (w : UInt8) (l h : Int64) : Option Int64 → Cut
  | some raw => highI w l h (if raw.toInt > upperI w then Int64.ofInt (upperI w) else raw)
  | none => .accept none

/-- Clamp the right floor to the nonnegative part of its own format. -/
def clipFloor (w : UInt8) (l h : Int64) : Option Int64 → Cut
  | some raw => lowI w l h (if raw.toInt > upperI w then Int64.ofInt (upperI w)
      else if raw < 0 then 0 else raw)
  | none => .accept none

/-- The lower bound is skipped when either intermediate overflows. -/
def rawFloor (l k c : Int64) : Option Int64 :=
  (checkedMul l k).bind fun v => checkedSub v c

/-- The forward signed routine requires nonnegative endpoints, but
the two widths may differ. -/
def forwardI (s : Span) (k : Int64) (t : Span) (c : Int64) : Option TightenResult :=
  match s, t with
  | .signed u l h, .signed v p q =>
    if k < 2 ∨ l < 0 ∨ p < 0 then some .same
    else (rawReach q c k).map fun raw =>
      (clipReach u l h raw).both (clipFloor v p q (rawFloor l k c))
  | _, _ => some .same

variable {h c k l : Int64} {w : UInt8}

theorem rawReach_exact (nonneg : 0 ≤ h.toInt) (large : 2 ≤ k.toInt) (c : Int64) :
    ∃ z, rawReach h c k = some (some z) ∧ z.toInt = (h.toInt + c.toInt) / k.toInt := by
  unfold rawReach
  cases ans : checkedAdd h c with
  | some sum =>
    obtain ⟨z, ok⟩ := Option.isSome_iff_exists.mp ((floorDivPos_defined sum k).mpr (by omega))
    exact ⟨z, congrArg some ok, by rw [((floorDivPos_eq ..).mp ok).2, (checkedAdd_eq ..).mp ans]⟩
  | none =>
    rw [checkedAdd_exact, represent_none] at ans
    have hi := fits_word h
    have right := fits_word c
    unfold Fits at *
    have positive : 0 < c.toInt := by omega
    have hx : (h.toUInt64.toNat : Int) = h.toInt := by
      rw [positive_repr nonneg, Int.toNat_of_nonneg nonneg]
    obtain ⟨sum, built, actual⟩ := wide_sum hx (scaled_word positive) (by omega)
    obtain ⟨z, result, eq⟩ := word_divide actual (scaled_word (k := k) (by omega)) (by omega)
    have fits := half_signed (x := sum) large
    rw [actual] at fits
    refine ⟨z.toInt64, ?_, (to_signed (by omega)).trans eq⟩
    simp only [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, Int64.toInt_zero,
      nonneg, positive, and_self, ↓reduceIte, built, result, Option.bind_eq_bind, Option.bind_some]
    rfl

theorem rawFloor_exact {z : Int64} (ok : rawFloor l k c = some z) :
    z.toInt = k.toInt * l.toInt - c.toInt := by
  obtain ⟨v, prod, sub⟩ := Option.bind_eq_some_iff.mp ok
  rw [(checkedSub_eq ..).mp sub, (checkedMul_eq ..).mp prod, Int.mul_comm]

theorem clipReach_eq (good : (boxI w l h).Good) (z : Int64) :
    clipReach w l h (some z) = cutHigh (boxI w l h) z.toInt := by
  rw [clipReach, highI_eq]
  split
  · simp only [boxI, Range.Good, Format.lo, Format.hi, cutHigh, upperI_exact] at *
    grind
  · rfl

theorem clipFloor_eq (good : (boxI w l h).Good) {z : Int64}
    (nonneg : 0 ≤ l.toInt) (within : z.toInt ≤ upperI w) :
    clipFloor w l h (some z) = cutLow (boxI w l h) z.toInt := by
  rw [clipFloor, ite_eq_right (Int.not_lt.mpr within), lowI_eq]
  split
  · simp only [boxI, Range.Good, Format.lo, Format.hi, cutLow, Int64.lt_iff_toInt_lt,
      Int64.toInt_zero] at *
    grind
  · rfl

theorem clipFloor_refines (good : (boxI w l h).Good) (raw : Option Int64) :
    (clipFloor w l h raw).Refines (.signed w l h) := by
  cases raw with
  | none => trivial
  | some z =>
    rw [clipFloor, lowI_eq]
    exact low_refines rfl good _

theorem clipFloor_keeps {r : Range} {x y : Int} (good : (boxI w l h).Good)
    (nonneg : 0 ≤ l.toInt) (hy : (boxI w l h).Holds y)
    (hx : r.Holds x) {left : Int64} (lo : r.lo = left.toInt)
    (large : 2 ≤ k.toInt) (holds : inequality k.toInt 1 c.toInt x y) :
    (clipFloor w l h (rawFloor left k c)).Keeps y := by
  cases eq : rawFloor left k c with
  | none => trivial
  | some z =>
    have le := (forward_bounds (by omega) hx hy holds).2
    rw [lo, ← rawFloor_exact eq] at le
    have fits : y ≤ upperI w := (good.fits hy).2
    rw [clipFloor_eq good nonneg (Int.le_trans le fits)]
    exact low_keeps good hy le

theorem forwardI_sound {s t : Span} (left : s.Valid) (right : t.Valid) (k c : Int64) :
    Solves s t (inequality k.toInt 1 c.toInt) (forwardI s k t c) := by
  cases s <;> cases t <;> try exact Solves.unchanged ..
  rename_i u a b v p q
  have gl : (boxI u a b).Good := left _ rfl
  have gr : (boxI v p q).Good := right _ rfl
  rw [forwardI]
  split
  · exact Solves.unchanged ..
  · rename_i ok
    simp only [Int64.lt_iff_toInt_lt, Int64.toInt_zero, show (2 : Int64).toInt = 2 by decide] at ok
    have large : 2 ≤ k.toInt := by omega
    have positive : 0 ≤ p.toInt := by omega
    have ordered : p.toInt ≤ q.toInt := gr.2.1
    obtain ⟨z, eq, exactZ⟩ := rawReach_exact (h := q) (by omega) large c
    rw [eq, Option.map_some, clipReach_eq gl, exactZ]
    refine solve (a := boxI u a b) (b := boxI v p q) rfl rfl
      (high_refines rfl gl _) (clipFloor_refines gr _) ?_
    intro x y hx hy valid
    exact ⟨high_keeps gl hx (forward_bounds (by omega) hx hy valid).1,
      clipFloor_keeps gr positive hy hx rfl large valid⟩

end Blood.Prove.Stamped
