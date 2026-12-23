import Blood.Prove.Stamped.Domain

namespace Blood.Prove.Stamped
open Numeric

/-- Four corner values of the bilinear product, in the order used by
the verifier. The bounds below do not require a choice of bit width. -/
structure Corners where
  /-- Lower times lower. -/
  a : Int
  /-- Lower times upper. -/
  b : Int
  /-- Upper times lower. -/
  c : Int
  /-- Upper times upper. -/
  d : Int
deriving DecidableEq, Repr

namespace Corners

/-- Values of the product at all four endpoint combinations. -/
def ofBounds (l h p q : Int) : Corners := ⟨l*p, l*q, h*p, h*q⟩

/-- Running minimum. -/
def low (v : Corners) : Int := min v.d (min v.c (min v.a v.b))

/-- Running maximum. -/
def high (v : Corners) : Int := max v.d (max v.c (max v.a v.b))

/-- A closed interval contains the extremal values. -/
def Within (v : Corners) (lo hi : Int) : Prop := lo ≤ v.low ∧ v.high ≤ hi

variable {v : Corners} {l h p q lo hi x y : Int}

theorem extrema : v.Within lo hi ↔
    (lo ≤ v.a ∧ v.a ≤ hi) ∧ (lo ≤ v.b ∧ v.b ≤ hi) ∧
    (lo ≤ v.c ∧ v.c ≤ hi) ∧ (lo ≤ v.d ∧ v.d ≤ hi) := by
  simp only [Within, low, high, Int.le_min, Int.max_le]
  grind

theorem ordered (v : Corners) : v.low ≤ v.high := by
  exact Int.le_trans (Int.min_le_left ..) (Int.le_max_left ..)

private theorem along_right (hx : l ≤ x ∧ x ≤ h) (a : lo ≤ l*y ∧ l*y ≤ hi)
    (b : lo ≤ h*y ∧ h*y ≤ hi) : lo ≤ x*y ∧ x*y ≤ hi := by
  by_cases pos : 0 ≤ y
  · exact ⟨Int.le_trans a.1 (Int.mul_le_mul_of_nonneg_right hx.1 pos),
      Int.le_trans (Int.mul_le_mul_of_nonneg_right hx.2 pos) b.2⟩
  · have neg : y ≤ 0 := by omega
    exact ⟨Int.le_trans b.1 (Int.mul_le_mul_of_nonpos_right hx.2 neg),
      Int.le_trans (Int.mul_le_mul_of_nonpos_right hx.1 neg) a.2⟩

private theorem along_left (hy : p ≤ y ∧ y ≤ q) (a : lo ≤ x*p ∧ x*p ≤ hi)
    (b : lo ≤ x*q ∧ x*q ≤ hi) : lo ≤ x*y ∧ x*y ≤ hi := by
  rw [Int.mul_comm x] at a b ⊢
  exact along_right hy a b

theorem cover (ends : (ofBounds l h p q).Within lo hi)
    (hx : l ≤ x ∧ x ≤ h) (hy : p ≤ y ∧ y ≤ q) : lo ≤ x*y ∧ x*y ≤ hi := by
  obtain ⟨a, b, c, d⟩ := extrema.mp ends
  exact along_right hx (along_left hy a b) (along_left hy c d)

theorem all_products (a : l ≤ h) (b : p ≤ q) :
    (ofBounds l h p q).Within lo hi ↔
      ∀ u w, l ≤ u ∧ u ≤ h → p ≤ w ∧ w ≤ q → lo ≤ u*w ∧ u*w ≤ hi := by
  constructor
  · exact fun ok _ _ => cover ok
  · intro covers
    have ll := And.intro (Int.le_refl l) a
    have hh := And.intro a (Int.le_refl h)
    have pp := And.intro (Int.le_refl p) b
    have qq := And.intro b (Int.le_refl q)
    exact extrema.mpr ⟨covers l p ll pp, covers l q ll qq, covers h p hh pp, covers h q hh qq⟩

/-- Any interval covering the rectangle's image contains this hull. -/
theorem least (a : l ≤ h) (b : p ≤ q)
    (ok : ∀ u w, l ≤ u ∧ u ≤ h → p ≤ w ∧ w ≤ q → lo ≤ u*w ∧ u*w ≤ hi)
    (hx : (ofBounds l h p q).low ≤ x ∧ x ≤ (ofBounds l h p q).high) :
    lo ≤ x ∧ x ≤ hi := by
  have bounds := (all_products a b).mpr ok
  exact ⟨Int.le_trans bounds.1 hx.1, Int.le_trans hx.2 bounds.2⟩

end Corners

end Blood.Prove.Stamped
