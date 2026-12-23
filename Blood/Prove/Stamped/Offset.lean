import Blood.Prove.Stamped.SignedSteps
import Blood.Prove.Stamped.UnsignedSteps

namespace Blood.Prove.Stamped
open Numeric

open Witness

/-- Complete behavior of the two machine implementations, including
inputs outside the interval invariant. -/
def refineOffsets (s : Span) (a : Int64) (t : Span) (b : Int64) (bound : Bound) :
    TightenResult :=
  let up := edgeWeight b a bound
  let down := reverseWeight a b bound
  match s, t with
  | .unsigned u l h, .unsigned v p q =>
    (upperStepU u l h q up).both (lowerStepU v p q l down)
  | .signed u l h, .signed v p q =>
    (upperStepI u l h q up).both (lowerStepI v p q l down)
  | _, _ => .same

variable {l r : Range} {s t : Span} {a b : Int64} {bound : Bound}

theorem refineOffsets_eq (left : s.Valid) (right : t.Valid) (a b : Int64) (bound : Bound) :
    refineOffsets s a t b bound = tightenSpans s a t b bound := by
  cases s <;> cases t <;> try rfl
  · rename_i u low high v p q
    have gl : (boxU u low high).Good := left _ rfl
    have gr : (boxU v p q).Good := right _ rfl
    change (upperStepU u low high q _).both (lowerStepU v p q low _) =
      tightenPair (boxU u low high) (boxU v p q) a b bound
    unfold tightenPair
    cases edgeWeight b a bound <;> cases reverseWeight a b bound <;>
      simp only [upperStepU_eq gl, lowerStepU_eq gr, upperOffset, lowerOffset] <;> rfl
  · rename_i u low high v p q
    have gl : (boxI u low high).Good := left _ rfl
    have gr : (boxI v p q).Good := right _ rfl
    change (upperStepI u low high q _).both (lowerStepI v p q low _) =
      tightenPair (boxI u low high) (boxI v p q) a b bound
    unfold tightenPair
    cases edgeWeight b a bound <;> cases reverseWeight a b bound <;>
      simp only [upperStepI_eq gl, lowerStepI_eq gr, upperOffset, lowerOffset] <;> rfl

theorem refineOffsets_sound (left : s.Valid) (right : t.Valid) (a b : Int64) (bound : Bound) :
    Solves s t (comparison a b bound) (some (refineOffsets s a t b bound)) := by
  rw [refineOffsets_eq left right]
  exact tightenSpans_sound left right a b bound

theorem TightenResult.Sound.excludes {law : Int → Int → Prop}
    (ok : TightenResult.Sound s t law .conflict) (da : s.decode = some l)
    (db : t.decode = some r) : ¬∃ x y, l.Holds x ∧ r.Holds y ∧ law x y := by
  rintro ⟨x, y, hx, hy, xy⟩
  exact ok.keeps l r x y da db hx hy xy

theorem conflict_iff (da : s.decode = some l) (db : t.decode = some r)
    (gl : l.Good) (gr : r.Good) (family : l.fmt.sign = r.fmt.sign)
    (computed : (edgeWeight b a bound).isSome ∨ (reverseWeight a b bound).isSome) :
    refineOffsets s a t b bound = .conflict ↔
      ¬∃ x y, l.Holds x ∧ r.Holds y ∧ comparison a b bound x y := by
  rw [refineOffsets_eq (of_decoded da gl) (of_decoded db gr)]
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
    unfold tightenPair
    rcases computed with up | down
    · obtain ⟨k, eq⟩ := Option.isSome_iff_exists.mp up
      have step := ((edgeWeight_exact ..).mp eq).2
      have bad : r.hi + k.toInt < l.lo := by
        cases bound <;> simp [penalty] at step sep <;> omega
      rw [eq, upperOffset, cutHigh, ite_eq_left bad]
      rfl
    · obtain ⟨k, eq⟩ := Option.isSome_iff_exists.mp down
      have step := ((reverseWeight_exact ..).mp eq).2
      have bad : r.hi < l.lo + k.toInt := by omega
      rw [eq, lowerOffset, cutLow, ite_eq_left bad]
      cases upperOffset l r (edgeWeight b a bound) <;> rfl

end Blood.Prove.Stamped
