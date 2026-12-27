import Blood.Prove.Stamped.SplitQuotient
import Blood.Prove.Stamped.Affine

namespace Blood.Prove.Stamped
open Numeric

/-- The lower clamp uses the unscaled operand's width. -/
def floorU (v : UInt8) (p q l d : UInt64) (c : Int64) : Cut :=
  applyFloor (lowU v p q) (scaledFloor l d c (UInt64.ofNat (upperU v)))

/-- Classify before converting an upper bound to a word. -/
def capU (v : UInt8) (p q h d : UInt64) (c : Int64) : Cut :=
  applyTop (highU v p q) (scaledTop h d c (UInt64.ofNat (upperU v)))

/-- The unsigned reduction of k*x - y ≤ c. -/
def forwardU (s : Span) (k : Int64) (t : Span) (c : Int64) : TightenResult :=
  match s, t with
  | .unsigned u l h, .unsigned v p q =>
    if k < 2 then .same else
      (cutHigh (boxU u l h) ((q.toNat + c.toInt) / k.toInt)).both
        (floorU v p q l k.toUInt64 c)
  | _, _ => .same

/-- The unsigned reduction of y - k*x ≤ c, before the caller swaps sides. -/
def backwardU (s : Span) (k : Int64) (t : Span) (c : Int64) : TightenResult :=
  match s, t with
  | .unsigned u l h, .unsigned v p q =>
    if u ≠ v ∨ k < 2 then .same else
      (cutLow (boxU u l h) (-((c.toInt - p.toNat) / k.toInt))).both
        (capU u p q h k.toUInt64 c)
  | _, _ => .same

variable {s t : Span} {v : UInt8} {p q : UInt64} {k : Int64}

theorem floorU_eq (good : (boxU v p q).Good) (pos : 0 < k.toInt) (l : UInt64) (c : Int64) :
    floorU v p q l k.toUInt64 c = cutLow (boxU v p q) (k.toInt * l.toNat - c.toInt) := by
  have hi : (boxU v p q).hi ≤ ((UInt64.ofNat (upperU v)).toNat : Int) := by
    rw [upperU_exact]
    exact good.2.2
  rw [floorU, applyFloor_exact good.1 good.2.1 hi (fun z _ => lowU_eq v p q z),
    scaled_word pos, Int.mul_comm]

theorem capU_eq (good : (boxU v p q).Good) (pos : 0 < k.toInt) (h : UInt64) (c : Int64) :
    capU v p q h k.toUInt64 c = cutHigh (boxU v p q) (k.toInt * h.toNat + c.toInt) := by
  have hi : (boxU v p q).hi ≤ ((UInt64.ofNat (upperU v)).toNat : Int) := by
    rw [upperU_exact]
    exact good.2.2
  rw [capU, applyTop_exact good.1 good.2.1 hi (fun z _ => highU_eq v p q z),
    scaled_word pos, Int.mul_comm]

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
    rw [floorU_eq gr (by omega)]
    refine solve (a := boxU u l h) (b := boxU v p q) rfl rfl
      (high_refines rfl gl _) (low_refines rfl gr _) ?_
    intro x y hx hy le
    obtain ⟨upper, lower⟩ := forward_bounds (by omega) hx hy le
    exact ⟨high_keeps gl hx upper, low_keeps gr hy lower⟩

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
    have same := Classical.byContradiction (mt Or.inl ok)
    subst v
    rw [capU_eq gr (by omega)]
    refine solve (a := boxU u l h) (b := boxU u p q) rfl rfl
      (low_refines rfl gl _) (high_refines rfl gr _) ?_
    intro x y hx hy le
    obtain ⟨lower, upper⟩ := backward_bounds (by omega) hx hy le
    exact ⟨low_keeps gl hx lower, high_keeps gr hy upper⟩

end Blood.Prove.Stamped
