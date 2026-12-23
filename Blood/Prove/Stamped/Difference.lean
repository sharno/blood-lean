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

/-- Offsets at the other end must be checked independently. A valid
difference can have an unrepresentable negation. -/
def reverseWeight (a b : Int64) (bound : Bound) : Option Int64 := do
  let d ← checkedSub a b
  match bound with
  | .strict => checkedAdd d 1
  | .inclusive => some d

theorem reverseWeight_exact (a b v : Int64) (kind : Bound) :
    reverseWeight a b kind = some v ↔
      Fits (a.toInt - b.toInt) ∧ v.toInt = a.toInt - b.toInt + penalty kind := by
  simp only [reverseWeight, Option.bind_eq_bind, Option.bind_eq_some_iff, checkedSub_eq]
  constructor
  · rintro ⟨d, eq, result⟩
    refine ⟨by rw [← eq]; exact fits_word d, ?_⟩
    cases kind <;> simp [checkedAdd_eq, penalty, Int64.toInt_one] at result ⊢ <;> grind
  · rintro ⟨fits, answer⟩
    have eq := Int64.toInt_ofInt_of_le fits.1 fits.2
    refine ⟨_, eq, ?_⟩
    cases kind with
    | strict => rw [checkedAdd_eq, eq, Int64.toInt_one]; exact answer
    | inclusive =>
      rw [Option.some.injEq, ← Int64.toInt_inj, eq]
      simpa [penalty] using answer.symm

/-- Apply a representable offset at the upper end. -/
def upperOffset (l r : Range) : Option Int64 → Cut
  | some k => cutHigh l (r.hi + k.toInt)
  | none => .accept none

/-- Apply a representable offset at the lower end. -/
def lowerOffset (l r : Range) : Option Int64 → Cut
  | some k => cutLow r (l.lo + k.toInt)
  | none => .accept none

/-- Each side uses its own checked arithmetic. -/
def tightenPair (l r : Range) (a b : Int64) (bound : Bound) : TightenResult :=
  (upperOffset l r (edgeWeight b a bound)).both (lowerOffset l r (reverseWeight a b bound))

/-- The comparison concerns two integers of the same sign family.
There is deliberately no common width requirement. -/
def tightenSpans (s : Span) (a : Int64) (t : Span) (b : Int64) (bound : Bound) :
    TightenResult :=
  match s.decode, t.decode with
  | some l, some r =>
    if l.fmt.sign = r.fmt.sign then tightenPair l r a b bound else .same
  | none, _ | some _, none => .same

variable {l r : Range} {s t : Span} {x y : Int} {a b : Int64} {bound : Bound}

theorem upper_keeps (gl : l.Good) (hx : l.Holds x) (hy : r.Holds y)
    (le : comparison a b bound x y) :
    (upperOffset l r (edgeWeight b a bound)).Keeps x := by
  cases h : edgeWeight b a bound with
  | none => trivial
  | some k =>
    have step := ((edgeWeight_exact ..).mp h).2
    apply high_keeps gl hx
    unfold comparison at le
    have right := hy.2
    cases bound <;> simp [penalty] at le step <;> omega

theorem lower_keeps (gr : r.Good) (hx : l.Holds x) (hy : r.Holds y)
    (le : comparison a b bound x y) :
    (lowerOffset l r (reverseWeight a b bound)).Keeps y := by
  cases h : reverseWeight a b bound with
  | none => trivial
  | some k =>
    have step := ((reverseWeight_exact ..).mp h).2
    apply low_keeps gr hy
    unfold comparison at le
    have left := hx.1
    omega

theorem tightenPair_sound (da : s.decode = some l) (db : t.decode = some r)
    (gl : l.Good) (gr : r.Good) (a b : Int64) (bound : Bound) :
    Solves s t (comparison a b bound) (some (tightenPair l r a b bound)) := by
  apply solve da db
  · cases edgeWeight b a bound with
    | none => trivial
    | some k => exact high_refines da gl _
  · cases reverseWeight a b bound with
    | none => trivial
    | some k => exact low_refines db gr _
  · exact fun _ _ hx hy h => ⟨upper_keeps gl hx hy h, lower_keeps gr hx hy h⟩

theorem tightenSpans_sound (left : s.Valid) (right : t.Valid) (a b : Int64) (bound : Bound) :
    Solves s t (comparison a b bound) (some (tightenSpans s a t b bound)) := by
  cases da : s.decode <;> cases db : t.decode <;>
    simp only [tightenSpans, da, db] <;> try exact Solves.unchanged ..
  split
  · exact tightenPair_sound da db (left _ da) (right _ db) a b bound
  · exact Solves.unchanged ..

end Blood.Prove.Stamped
