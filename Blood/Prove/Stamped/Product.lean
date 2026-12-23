import Blood.Prove.Stamped.Corners
import Blood.Prove.Signed.Multiply

namespace Blood.Prove.Stamped
open Numeric

/-- Branch order in the running minimum and maximum updates. -/
def smaller (x y : Int64) := if x < y then x else y

/-- Ties retain the second operand in either update. -/
def larger (x y : Int64) := if x > y then x else y

theorem smaller_exact (x y : Int64) : (smaller x y).toInt = min x.toInt y.toInt := by
  simp only [smaller, Int64.lt_iff_toInt_lt, Int.min_def]
  split <;> split <;> omega

theorem larger_exact (x y : Int64) : (larger x y).toInt = max x.toInt y.toInt := by
  simp only [larger, gt_iff_lt, Int64.lt_iff_toInt_lt, Int.max_def]
  split <;> split <;> omega

/-- Four representable products still need the final width check. -/
def checkCorners (w : UInt8) (a b c d : Int64) : Option (Int64 × Int64) :=
  let low := smaller d (smaller c (smaller a b))
  let high := larger d (larger c (larger a b))
  if lowerI w ≤ low.toInt ∧ high.toInt ≤ upperI w then some (low, high) else none

/-- All four checked multiplications are required. -/
def signedProduct (w : UInt8) (l h p q : Int64) : Option (Int64 × Int64) := do
  if w = 0 ∨ 64 < w ∨ h < l ∨ q < p then none
  else
    let a ← checkedMul l p
    let b ← checkedMul l q
    let c ← checkedMul h p
    let d ← checkedMul h q
    checkCorners w a b c d

variable {lo hi : Int64} {w : UInt8} {v : Corners}

theorem checkCorners_exact (w : UInt8) (a b c d : Int64) :
    let corners : Corners := ⟨a.toInt, b.toInt, c.toInt, d.toInt⟩
    checkCorners w a b c d = some (lo, hi) ↔
      corners.Within (lowerI w) (upperI w) ∧
      lo.toInt = corners.low ∧ hi.toInt = corners.high := by
  simp only [checkCorners, smaller_exact, larger_exact, Corners.Within, Corners.low, Corners.high]
  split
  · simp only [Option.some.injEq, Prod.mk.injEq, ← Int64.toInt_inj, smaller_exact, larger_exact]
    grind
  · simp only [reduceCtorEq, false_iff]
    grind

private theorem required (v : Corners) (fits : v.Within (lowerI w) (upperI w)) :
    Fits v.a ∧ Fits v.b ∧ Fits v.c ∧ Fits v.d := by
  have := widths w
  rw [Corners.extrema] at fits
  unfold Fits
  omega

/-- The checked machine operations implement an exact hull, including
all rejection paths for invalid width, inverted endpoints and overflow. -/
theorem signedProduct_exact (w : UInt8) (l h p q : Int64) :
    let c := Corners.ofBounds l.toInt h.toInt p.toInt q.toInt
    signedProduct w l h p q = some (lo, hi) ↔
      (0 < w.toNat ∧ w.toNat ≤ 64 ∧ l.toInt ≤ h.toInt ∧ p.toInt ≤ q.toInt) ∧
      c.Within (lowerI w) (upperI w) ∧ lo.toInt = c.low ∧ hi.toInt = c.high := by
  dsimp only
  unfold signedProduct
  have valid : (w = 0 ∨ 64 < w ∨ h < l ∨ q < p) ↔
      ¬(0 < w.toNat ∧ w.toNat ≤ 64 ∧ l.toInt ≤ h.toInt ∧ p.toInt ≤ q.toInt) := by
    simp only [← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt, UInt8.toNat_zero,
      show (64 : UInt8).toNat = 64 by decide, Int64.lt_iff_toInt_lt]
    omega
  split
  · rename_i bad
    simp [valid.mp bad]
  · rename_i ok
    have good := Decidable.byContradiction (mt valid.mpr ok)
    simp only [good, true_and, Option.bind_eq_bind, Option.bind_eq_some_iff, checkedMul_eq]
    constructor
    · rintro ⟨a, ha, b, hb, c, hc, d, hd, answer⟩
      have spec := (checkCorners_exact ..).mp answer
      rw [ha, hb, hc, hd] at spec
      exact spec
    · intro answer
      obtain ⟨ha, hb, hc, hd⟩ := required _ answer.1
      dsimp only [Corners.ofBounds] at ha hb hc hd
      refine ⟨_, Int64.toInt_ofInt_of_le ha.1 ha.2, _, Int64.toInt_ofInt_of_le hb.1 hb.2,
        _, Int64.toInt_ofInt_of_le hc.1 hc.2, _, Int64.toInt_ofInt_of_le hd.1 hd.2, ?_⟩
      apply (checkCorners_exact ..).mpr
      rw [Int64.toInt_ofInt_of_le ha.1 ha.2, Int64.toInt_ofInt_of_le hb.1 hb.2,
        Int64.toInt_ofInt_of_le hc.1 hc.2, Int64.toInt_ofInt_of_le hd.1 hd.2]
      exact answer

theorem signedProduct_sound {l h p q : Int64} (result : signedProduct w l h p q = some (lo, hi))
    {x y : Int} (left : l.toInt ≤ x ∧ x ≤ h.toInt) (right : p.toInt ≤ y ∧ y ≤ q.toInt) :
    (lo.toInt ≤ x*y ∧ x*y ≤ hi.toInt) ∧ Format.Fits ⟨.signed, w⟩ (x*y) := by
  obtain ⟨_, fits, a, b⟩ := (signedProduct_exact ..).mp result
  rw [a, b]
  exact ⟨Corners.cover ⟨Int.le_refl _, Int.le_refl _⟩ left right, Corners.cover fits left right⟩

/-- Rejection can be characterized without mentioning machine products
or their evaluation order. -/
theorem signedProduct_accepts (w : UInt8) (l h p q : Int64) :
    (signedProduct w l h p q).isSome ↔
      (0 < w.toNat ∧ w.toNat ≤ 64 ∧ l.toInt ≤ h.toInt ∧ p.toInt ≤ q.toInt) ∧
      ∀ x y, l.toInt ≤ x ∧ x ≤ h.toInt → p.toInt ≤ y ∧ y ≤ q.toInt →
        Format.Fits ⟨.signed, w⟩ (x*y) := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨lo, hi⟩, result⟩
    exact ⟨((signedProduct_exact ..).mp result).1,
      fun _ _ hx hy => (signedProduct_sound result hx hy).2⟩
  · rintro ⟨valid, all⟩
    let v := Corners.ofBounds l.toInt h.toInt p.toInt q.toInt
    have fits : v.Within (lowerI w) (upperI w) :=
      (Corners.all_products valid.2.2.1 valid.2.2.2).mpr all
    have lfits : Format.Fits ⟨.signed, w⟩ v.low := ⟨fits.1, Int.le_trans v.ordered fits.2⟩
    have hfits : Format.Fits ⟨.signed, w⟩ v.high := ⟨Int.le_trans fits.1 v.ordered, fits.2⟩
    exact ⟨(_, _), (signedProduct_exact ..).mpr ⟨valid, fits, fits_i lfits, fits_i hfits⟩⟩

theorem signedProduct_least {l h p q : Int64} (result : signedProduct w l h p q = some (lo, hi))
    {a b : Int} (covers : ∀ x y, l.toInt ≤ x ∧ x ≤ h.toInt → p.toInt ≤ y ∧ y ≤ q.toInt →
      a ≤ x*y ∧ x*y ≤ b) : a ≤ lo.toInt ∧ hi.toInt ≤ b := by
  obtain ⟨valid, _, hlo, hhi⟩ := (signedProduct_exact ..).mp result
  rw [hlo, hhi]
  exact (Corners.all_products valid.2.2.1 valid.2.2.2).mpr covers

end Blood.Prove.Stamped
