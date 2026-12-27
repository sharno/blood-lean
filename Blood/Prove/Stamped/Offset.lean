import Blood.Prove.Stamped.Ordered

namespace Blood.Prove.Stamped
open Numeric

open Witness

/-- Recover the original widths after the ordered comparison. -/
def recover (high low : UInt64 → Span) : OrderedTighten → TightenResult
  | .conflict => .conflict
  | .bounds h l => changes (h.map high) (l.map low)

/-- All machine inputs are handled. A mixed sign family has no common ordering. -/
def refineOffsets (s : Span) (a : Int64) (t : Span) (b : Int64) (bound : Bound) :
    TightenResult :=
  let d := exactDelta b a bound
  match s, t with
  | .unsigned u l h, .unsigned v p q =>
    recover (.unsigned u l) (fun x => .unsigned v x q)
      (orderedDelta ⟨l, h⟩ ⟨p, q⟩ d)
  | .signed u l h, .signed v p q =>
    recover (fun x => .signed u l (unbiasInt x)) (fun x => .signed v (unbiasInt x) q)
      (orderedDelta ⟨biasInt l, biasInt h⟩ ⟨biasInt p, biasInt q⟩ d)
  | .unsigned .., .signed .. | .signed .., .unsigned .. => .same

variable {l r : Range} {s t : Span} {a b : Int64} {bound : Bound}

-- Both endpoint encodings use the same translation. Its constant therefore
-- cancels on each comparison, even when the two widths differ.
private theorem recover_exact (left right : USpan) (shift : Int) (high low : UInt64 → Span)
    (ll : (left.lo.toNat : Int) = l.lo + shift) (lh : (left.hi.toNat : Int) = l.hi + shift)
    (rl : (right.lo.toNat : Int) = r.lo + shift) (rh : (right.hi.toNat : Int) = r.hi + shift)
    (ordered : l.lo ≤ l.hi)
    (putHigh : ∀ z, l.lo ≤ z → z < l.hi →
      high (UInt64.ofNat (z + shift).toNat) = Range.encode { l with hi := z })
    (putLow : ∀ z, r.lo < z → z ≤ r.hi →
      low (UInt64.ofNat (z + shift).toNat) = Range.encode { r with lo := z }) :
    recover high low (orderedDelta left right (exactDelta b a bound)) =
      tightenPair l r a b bound := by
  have val : (exactDelta b a bound).value = b.toInt - a.toInt - penalty bound := by
    rw [exactDelta_value]
    cases bound <;> rfl
  rw [orderedDelta_exact left right (UInt64.le_iff_toNat_le.mpr (by omega)), val]
  let d := b.toInt - a.toInt - penalty bound
  have upper : (right.hi.toNat : Int) + d = r.hi + d + shift := by omega
  have lower : (left.lo.toNat : Int) - d = l.lo - d + shift := by omega
  change recover high low (orderedSpec left right d) =
    (cutHigh l (r.hi + d)).both (cutLow r (l.lo - d))
  have cancel (x y : Int) : x + shift < y + shift ↔ x < y := by omega
  simp only [orderedSpec, upper, lower]
  simp only [ll, lh, rl, cancel, cutHigh, cutLow]
  split
  · rfl
  · have ok : ¬ r.hi < l.lo - d := by omega
    rw [ite_eq_right ok]
    split
    · rename_i h
      split
      · rename_i q
        simp only [recover, Option.map_some, Cut.both, putHigh _ (by omega) h,
          putLow _ q (by omega)]
      · simp only [recover, Option.map_some, Option.map_none, Cut.both, putHigh _ (by omega) h]
    · split
      · rename_i q
        simp only [recover, Option.map_some, Option.map_none, Cut.both, putLow _ q (by omega)]
      · rfl

private theorem restore {x : Int} (fits : Fits x) :
    unbiasInt (UInt64.ofNat (x + 2^63).toNat) = Int64.ofInt x := by
  rw [← Int64.toInt_inj, unbias_value, UInt64.toNat_ofNat', Int64.toInt_ofInt, fits_bmod fits]
  unfold Fits at fits
  omega

theorem refineOffsets_eq (left : s.Valid) (a b : Int64) (bound : Bound) :
    refineOffsets s a t b bound = tightenSpans s a t b bound := by
  cases s <;> cases t <;> try rfl
  · rename_i u low high v p q
    have gl : (boxU u low high).Good := left _ rfl
    change recover _ _ (orderedDelta _ _ _) = tightenPair (boxU u low high) (boxU v p q) a b bound
    refine recover_exact _ _ 0 _ _ (by rfl) (by rfl) (by rfl) (by rfl) gl.2.1 ?_ ?_
    · intro z _ _
      simp [boxU, Range.encode]
    · intro z _ _
      simp [boxU, Range.encode]
  · rename_i u low high v p q
    have gl : (boxI u low high).Good := left _ rfl
    change recover _ _ (orderedDelta _ _ _) = tightenPair (boxI u low high) (boxI v p q) a b bound
    refine recover_exact _ _ (2^63) _ _ (bias_value low) (bias_value high)
      (bias_value p) (bias_value q) gl.2.1 ?_ ?_
    · intro z lo hi
      have fits : Fits z := ⟨Int.le_trans low.le_toInt lo, Int.lt_trans hi high.toInt_lt⟩
      rw [restore fits]
      simp [boxI, Range.encode]
    · intro z lo hi
      have fits : Fits z := ⟨Int.le_of_lt (Int.lt_of_le_of_lt p.le_toInt lo),
        Int.lt_of_le_of_lt hi q.toInt_lt⟩
      rw [restore fits]
      simp [boxI, Range.encode]

theorem refineOffsets_sound (left : s.Valid) (right : t.Valid) (a b : Int64) (bound : Bound) :
    Solves s t (comparison a b bound) (some (refineOffsets s a t b bound)) := by
  rw [refineOffsets_eq left]
  exact tightenSpans_sound left right a b bound

theorem TightenResult.Sound.excludes {law : Int → Int → Prop}
    (ok : TightenResult.Sound s t law .conflict) (da : s.decode = some l)
    (db : t.decode = some r) : ¬∃ x y, l.Holds x ∧ r.Holds y ∧ law x y := by
  rintro ⟨x, y, hx, hy, xy⟩
  exact ok.keeps l r x y da db hx hy xy

theorem conflict_iff (da : s.decode = some l) (db : t.decode = some r)
    (gl : l.Good) (gr : r.Good) (family : l.fmt.sign = r.fmt.sign) :
    refineOffsets s a t b bound = .conflict ↔
      ¬∃ x y, l.Holds x ∧ r.Holds y ∧ comparison a b bound x y := by
  rw [refineOffsets_eq (of_decoded da gl)]
  simp only [tightenSpans, da, db, family, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨_, eq, ok⟩ := tightenPair_sound da db gl gr a b bound
    rw [h] at eq
    cases eq
    exact ok.excludes da db
  · intro impossible
    have sep : ¬comparison a b bound l.lo r.hi :=
      fun h => impossible ⟨l.lo, r.hi, gl.left, gr.right, h⟩
    unfold comparison at sep
    have bad : r.hi + (b.toInt - a.toInt - penalty bound) < l.lo := by omega
    simp only [tightenPair, cutHigh, bad, ↓reduceIte, Cut.both]

end Blood.Prove.Stamped
