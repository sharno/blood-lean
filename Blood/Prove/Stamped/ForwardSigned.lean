import Blood.Prove.Stamped.Affine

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

/-- Compute the lower bound at the right operand's width, with full
cancellation before conversion to a signed endpoint. -/
def floorI (w : UInt8) (p q l k c : Int64) : Cut :=
  applyFloor (fun word => lowI w p q word.toInt64)
    (scaledFloor l.toUInt64 k.toUInt64 c (signedCap w))

/-- The forward signed routine requires nonnegative endpoints, but
the two widths may differ. -/
def forwardI (s : Span) (k : Int64) (t : Span) (c : Int64) : Option TightenResult :=
  match s, t with
  | .signed u l h, .signed v p q =>
    if k < 2 ∨ l < 0 ∨ p < 0 then some .same
    else (rawReach q c k).map fun raw =>
      (clipReach u l h raw).both (floorI v p q l k c)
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

theorem clipReach_eq (good : (boxI w l h).Good) (z : Int64) :
    clipReach w l h (some z) = cutHigh (boxI w l h) z.toInt := by
  rw [clipReach, highI_eq]
  split
  · simp only [boxI, Range.Good, Format.lo, Format.hi, cutHigh, upperI_exact] at *
    grind
  · rfl

theorem floorI_eq {p q : Int64} (good : (boxI w p q).Good) (lo : 0 ≤ p.toInt)
    (left : 0 ≤ l.toInt) (pos : 0 < k.toInt) (c : Int64) :
    floorI w p q l k c = cutLow (boxI w p q) (k.toInt * l.toInt - c.toInt) := by
  have hi : (boxI w p q).hi ≤ ((signedCap w).toNat : Int) := by
    rw [signedCap_eq]
    exact good.2.2
  have write (z : UInt64) (le : z ≤ signedCap w) :
      lowI w p q z.toInt64 = cutLow (boxI w p q) z.toNat := by
    rw [lowI_eq, cap_signed le]
  rw [floorI, applyFloor_exact lo good.2.1 hi write, unsigned_nonneg left,
    scaled_word pos, Int.mul_comm]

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
    rw [eq, Option.map_some, clipReach_eq gl, exactZ,
      floorI_eq gr positive (by omega) (by omega)]
    refine solve (a := boxI u a b) (b := boxI v p q) rfl rfl
      (high_refines rfl gl _) (low_refines rfl gr _) ?_
    intro x y hx hy valid
    exact ⟨high_keeps gl hx (forward_bounds (by omega) hx hy valid).1,
      low_keeps gr hy (forward_bounds (by omega) hx hy valid).2⟩

end Blood.Prove.Stamped
