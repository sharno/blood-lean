import Blood.Prove.Stamped.Cut

namespace Blood.Prove.Stamped
open Numeric

open Witness

/-- Extra unit needed to turn the strict inequality into a closed one. -/
def penalty : Bound → Int
  | .strict => 1
  | .inclusive => 0

/-- Constraint on actual endpoint values, with both offsets interpreted
mathematically. -/
def comparison (a b : Int64) (bound : Bound) (x y : Int) : Prop :=
  x + a.toInt + penalty bound ≤ y + b.toInt

/-- Exact arithmetic is essential even when neither offset fits an edge. -/
def tightenPair (l r : Range) (a b : Int64) (bound : Bound) : TightenResult :=
  let diff := b.toInt - a.toInt - penalty bound
  (cutHigh l (r.hi + diff)).both (cutLow r (l.lo - diff))

/-- The comparison concerns two integers of the same sign family.
There is deliberately no common width requirement. -/
def tightenSpans (s : Span) (a : Int64) (t : Span) (b : Int64) (bound : Bound) :
    TightenResult :=
  match s.decode, t.decode with
  | some l, some r =>
    if l.fmt.sign = r.fmt.sign then tightenPair l r a b bound else .same
  | none, _ | some _, none => .same

variable {l r : Range} {s t : Span}

theorem tightenPair_sound (da : s.decode = some l) (db : t.decode = some r)
    (gl : l.Good) (gr : r.Good) (a b : Int64) (bound : Bound) :
    Solves s t (comparison a b bound) (some (tightenPair l r a b bound)) := by
  refine solve da db (high_refines da gl _) (low_refines db gr _) ?_
  intro x y hx hy le
  unfold comparison at le
  obtain ⟨xl, xh⟩ := hx
  obtain ⟨yl, yh⟩ := hy
  exact ⟨high_keeps gl ⟨xl, xh⟩ (by omega), low_keeps gr ⟨yl, yh⟩ (by omega)⟩

theorem tightenSpans_sound (left : s.Valid) (right : t.Valid) (a b : Int64) (bound : Bound) :
    Solves s t (comparison a b bound) (some (tightenSpans s a t b bound)) := by
  cases da : s.decode <;> cases db : t.decode <;>
    simp only [tightenSpans, da, db] <;> try exact Solves.unchanged ..
  split
  · exact tightenPair_sound da db (left _ da) (right _ db) a b bound
  · exact Solves.unchanged ..

end Blood.Prove.Stamped
