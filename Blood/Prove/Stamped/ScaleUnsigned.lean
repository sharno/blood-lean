import Blood.Prove.Stamped.SplitQuotient

namespace Blood.Prove.Stamped
open Numeric

/-- A lower endpoint for the unscaled operand. A product too large
for a word cannot be rescued by a nonpositive offset. -/
def floorU (r : Range) (product c : Int) : Cut :=
  if product ≤ (Interval.ceiling : Int) then
    if c ≤ 0 ∧ r.fmt.hi < product - c then .conflict else cutLow r (product - c)
  else if c ≤ 0 then .conflict else .accept none

/-- A skipped upper bound never causes a contradiction. -/
def capU (r : Range) (product c : Int) : Cut :=
  if product ≤ (Interval.ceiling : Int) ∧ (c < 0 ∨ product + c ≤ r.fmt.hi) then
    cutHigh r (product + c)
  else .accept none

/-- The unsigned reduction of k*x - y ≤ c, including its overflow policy. -/
def forwardU (s : Span) (k : Int64) (t : Span) (c : Int64) : TightenResult :=
  match s, t with
  | .unsigned u l h, .unsigned v p q =>
    if k < 2 then .same else
      (cutHigh (boxU u l h) ((q.toNat + c.toInt) / k.toInt)).both
        (floorU (boxU v p q) (k.toInt * l.toNat) c.toInt)
  | _, _ => .same

/-- The unsigned reduction of y - k*x ≤ c, before the caller swaps sides. -/
def backwardU (s : Span) (k : Int64) (t : Span) (c : Int64) : TightenResult :=
  match s, t with
  | .unsigned u l h, .unsigned v p q =>
    if u ≠ v ∨ k < 2 then .same else
      (cutLow (boxU u l h) (-((c.toInt - p.toNat) / k.toInt))).both
        (capU (boxU v p q) (k.toInt * h.toNat) c.toInt)
  | _, _ => .same

variable {s t : Span} {r : Range} {y product c : Int}

theorem floorU_refines (dec : t.decode = some r) (good : r.Good) (x c : Int) :
    (floorU r x c).Refines t := by
  unfold floorU
  split <;> split <;> first | trivial | exact low_refines dec good _

theorem capU_refines (dec : t.decode = some r) (good : r.Good) (x c : Int) :
    (capU r x c).Refines t := by
  unfold capU
  split
  · exact high_refines dec good _
  · trivial

theorem floorU_keeps (good : r.Good) (bounded : r.fmt.hi ≤ (Interval.ceiling : Int))
    (hy : r.Holds y) (le : product - c ≤ y) : (floorU r product c).Keeps y := by
  have := (good.fits hy).2
  unfold floorU
  split
  · rw [ite_eq_right (by omega)]
    exact low_keeps good hy le
  · rw [ite_eq_right (by omega)]
    trivial

theorem capU_keeps (good : r.Good) (hy : r.Holds y) (le : y ≤ product + c) :
    (capU r product c).Keeps y := by
  unfold capU
  split
  · exact high_keeps good hy le
  · trivial

theorem forwardU_sound (left : s.Valid) (right : t.Valid) (k c : Int64) :
    Solves s t (inequality k.toInt 1 c.toInt) (some (forwardU s k t c)) := by
  cases s <;> cases t <;> try exact Solves.unchanged ..
  rename_i u l h v p q
  have gl : (boxU u l h).Good := left _ rfl
  have gr : (boxU v p q).Good := right _ rfl
  rw [forwardU]
  split
  · exact Solves.unchanged ..
  · rename_i large
    rw [Int64.lt_iff_toInt_lt, show (2 : Int64).toInt = 2 by decide] at large
    refine solve (a := boxU u l h) (b := boxU v p q) rfl rfl
      (high_refines rfl gl _) (floorU_refines rfl gr _ _) ?_
    intro x y hx hy le
    obtain ⟨upper, lower⟩ := forward_bounds (by omega) hx hy le
    exact ⟨high_keeps gl hx upper, floorU_keeps gr (Int.ofNat_le.mpr (widths v).1) hy lower⟩

theorem backwardU_sound (left : s.Valid) (right : t.Valid) (k c : Int64) :
    Solves s t (backward k.toInt c.toInt) (some (backwardU s k t c)) := by
  cases s <;> cases t <;> try exact Solves.unchanged ..
  rename_i u l h v p q
  have gl : (boxU u l h).Good := left _ rfl
  have gr : (boxU v p q).Good := right _ rfl
  rw [backwardU]
  split
  · exact Solves.unchanged ..
  · rename_i ok
    have large := mt Or.inr ok
    rw [Int64.lt_iff_toInt_lt, show (2 : Int64).toInt = 2 by decide] at large
    refine solve (a := boxU u l h) (b := boxU v p q) rfl rfl
      (low_refines rfl gl _) (capU_refines rfl gr _ _) ?_
    intro x y hx hy le
    obtain ⟨lower, upper⟩ := backward_bounds (by omega) hx hy le
    exact ⟨low_keeps gl hx lower, capU_keeps gr hy upper⟩

end Blood.Prove.Stamped
