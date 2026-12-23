import Blood.Prove.Stamped.Product
import Blood.Prove.Stamped.Wrap

namespace Blood.Prove.Stamped
open Numeric

/-- Test the extreme products of natural endpoints. -/
def mulU (w : UInt8) (l h p q : UInt64) : Verdict :=
  if h.toNat * q.toNat ≤ upperU w then .holds
  else if upperU w < l.toNat * p.toNat then .breaks
  else .unshown

/-- Negative endpoints require the four-corner helper. Otherwise
division by the high left operand suffices, unless that operand is zero. -/
def mulI (w : UInt8) (l h p q : Int64) : Verdict :=
  if l < 0 ∨ p < 0 then
    if (signedProduct w l h p q).isSome then .holds else .unshown
  else if h = 0 ∨ q ≤ Int64.ofInt (upperI w) / h then .holds
  else .unshown

/-- Verdict for a stamped multiplication. -/
def checkMul (w : UInt8) (signed : Bool) : Span → Span → Verdict :=
  inspectPair w signed (mulU w) (mulI w)

variable {w : UInt8} {x y : Int}

private theorem mulU_sound {l h p q : UInt64}
    (a : (l.toNat : Int) ≤ x ∧ x ≤ h.toNat) (b : (p.toNat : Int) ≤ y ∧ y ≤ q.toNat) :
    (mulU w l h p q).Sound (Format.Fits ⟨.unsigned, w⟩ (x*y)) := by
  have nonneg : 0 ≤ x*y := Int.mul_nonneg (by omega) (by omega)
  have low := Int.le_trans (Int.mul_le_mul_of_nonneg_right a.1 (Int.natCast_nonneg p.toNat))
    (Int.mul_le_mul_of_nonneg_left b.1 (by omega))
  have high := Int.le_trans (Int.mul_le_mul_of_nonneg_right a.2 (show 0 ≤ y by omega))
    (Int.mul_le_mul_of_nonneg_left b.2 (Int.natCast_nonneg h.toNat))
  rw [← Int.natCast_mul] at low high
  unfold mulU
  split
  · change 0 ≤ x*y ∧ x*y ≤ (upperU w : Int)
    omega
  split
  · change ¬ (0 ≤ x*y ∧ x*y ≤ (upperU w : Int))
    omega
  · trivial

private theorem mulI_sound {l h p q : Int64}
    (a : l.toInt ≤ x ∧ x ≤ h.toInt) (b : p.toInt ≤ y ∧ y ≤ q.toInt) :
    (mulI w l h p q).Sound (Format.Fits ⟨.signed, w⟩ (x*y)) := by
  unfold mulI
  split
  · split
    · rename_i accepted
      obtain ⟨⟨_, _⟩, answer⟩ := Option.isSome_iff_exists.mp accepted
      exact (signedProduct_sound answer a b).2
    · trivial
  · rename_i nonneg
    simp only [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at nonneg
    split
    · rename_i ok
      have widths' := widths w
      have bottom : 0 ≤ x*y := Int.mul_nonneg (by omega) (by omega)
      have top := Int.le_trans (Int.mul_le_mul_of_nonneg_right a.2 (show 0 ≤ y by omega))
        (Int.mul_le_mul_of_nonneg_left b.2 (by omega))
      change lowerI w ≤ x*y ∧ x*y ≤ upperI w
      by_cases zero : h = 0
      · rw [zero, Int64.toInt_zero, Int.zero_mul] at top
        omega
      have nz : h.toInt ≠ 0 := by simpa [← Int64.toInt_inj] using zero
      have pos : 0 < h.toInt := by omega
      have le := ok.resolve_left zero
      rw [Int64.le_iff_toInt_le, tdiv_eq _ _ nz (by omega), upperI_exact,
        Int.tdiv_eq_ediv_of_nonneg widths'.2.1, Int.le_ediv_iff_mul_le pos,
        Int.mul_comm] at le
      omega
    · trivial

theorem mul_sound {s t : Span} {r q : Range} {signed : Bool}
    (a : s.decode = some r) (b : t.decode = some q)
    (hx : r.Holds x) (hy : q.Holds y) :
    (checkMul w signed s t).Sound ((format w signed).Fits (x*y)) := by
  cases s <;> cases t <;> cases signed <;> try trivial
  · simp only [Span.decode, Option.some.injEq] at a b
    subst r q
    simp only [checkMul, inspectPair, Bool.false_eq_true, ↓reduceIte]
    split
    · exact mulU_sound hx hy
    · trivial
  · simp only [Span.decode, Option.some.injEq] at a b
    subst r q
    simp only [checkMul, inspectPair, ↓reduceIte]
    split
    · exact mulI_sound hx hy
    · trivial

end Blood.Prove.Stamped
