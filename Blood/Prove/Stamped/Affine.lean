import Blood.Prove.Stamped.Wide

namespace Blood.Prove.Stamped
open Numeric Witness

/-- The abstract product of the two words is the full mathematical product. -/
theorem mulWide_exact (x k : UInt64) :
    ((mulWide x k).lo.toNat : Int) + 2^64 * (mulWide x k).hi.toNat =
      (x.toNat : Int) * k.toNat := by
  have fits := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)).mpr
    (Nat.mul_lt_mul_of_lt_of_lt x.toNat_lt k.toNat_lt)
  simp only [mulWide, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits, ← Int.natCast_mul]
  omega

/-- Classification against the chosen type's range after cancellation. -/
def classifyProduct (cap : UInt64) (z : Int) : MulSub :=
  if z < 0 then .belowZero else
    if z ≤ cap.toNat then .inRange (UInt64.ofNat z.toNat) else .aboveMax

/-- The high word can be cancelled only when it is one and the low
word borrows from it. -/
def mulSubExact (x k mag cap : UInt64) : MulSub :=
  let p := mulWide x k
  if p.hi = 0 then
    if p.lo < mag then .belowZero else
      let v := p.lo - mag
      if v ≤ cap then .inRange v else .aboveMax
  else if p.hi = 1 ∧ p.lo < mag then
    let v := p.lo - mag
    if v ≤ cap then .inRange v else .aboveMax
  else .aboveMax

/-- For addition there is no cancellation, so a nonzero high word rejects. -/
def mulAddExact (x k inc cap : UInt64) : Option UInt64 :=
  let p := mulWide x k
  if p.hi = 0 ∧ p.lo ≤ cap ∧ inc ≤ cap - p.lo then some (p.lo + inc) else none

private theorem word_class {z : Int} (v cap : UInt64) (exact : (v.toNat : Int) = z) :
    (if v ≤ cap then MulSub.inRange v else .aboveMax) = classifyProduct cap z := by
  subst z
  simp [classifyProduct, UInt64.le_iff_toNat_le]
  omega

theorem mulSubExact_eq (x k mag cap : UInt64) :
    mulSubExact x k mag cap = classifyProduct cap ((x.toNat : Int) * k.toNat - mag.toNat) := by
  rw [← mulWide_exact]
  unfold mulSubExact
  generalize mulWide x k = p
  have m := mag.toNat_lt
  have c := cap.toNat_lt
  have l := p.lo.toNat_lt
  simp only [← UInt64.toNat_inj, UInt64.toNat_zero, UInt64.toNat_one, UInt64.lt_iff_toNat_lt]
  split
  · split
    · unfold classifyProduct
      split <;> first | rfl | omega
    · apply word_class
      rw [UInt64.toNat_sub]
      omega
  · split
    · apply word_class
      rw [UInt64.toNat_sub]
      omega
    · unfold classifyProduct
      split <;> first | omega | split <;> first | rfl | omega

theorem mulAddExact_eq (x k inc cap : UInt64) :
    mulAddExact x k inc cap =
      if (x.toNat : Int) * k.toNat + inc.toNat ≤ cap.toNat then
        some (UInt64.ofNat ((x.toNat : Int) * k.toNat + inc.toNat).toNat) else none := by
  rw [← mulWide_exact]
  unfold mulAddExact
  generalize mulWide x k = p
  have c := cap.toNat_lt
  simp only [← UInt64.toNat_inj, UInt64.toNat_zero, UInt64.le_iff_toNat_le]
  split
  · rename_i ok
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ok.2.1)] at ok
    split
    · rw [ok.1]
      simp [← Int.natCast_add, UInt64.ofNat_add]
    · omega
  · rename_i no
    split
    · have low : p.lo.toNat ≤ cap.toNat := by omega
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr low)] at no
      omega
    · rfl

/-- Clamp negative lower bounds to zero and reject a floor above the maximum. -/
def scaledFloor (x k : UInt64) (c : Int64) (cap : UInt64) : Option UInt64 :=
  if c ≤ 0 then mulAddExact x k (unsignedAbs c) cap else
    match mulSubExact x k c.toUInt64 cap with
    | .belowZero => some 0
    | .inRange v => some v
    | .aboveMax => none

/-- The upper endpoint distinguishes negative, representable and oversized results. -/
def scaledTop (x k : UInt64) (c : Int64) (cap : UInt64) : MulSub :=
  if c < 0 then mulSubExact x k (unsignedAbs c) cap else
    match mulAddExact x k c.toUInt64 cap with
    | some v => .inRange v
    | none => .aboveMax

theorem unsignedAbs_neg {c : Int64} (h : c.toInt < 0) :
    ((unsignedAbs c).toNat : Int) = -c.toInt := by
  have lt : c < 0 := Int64.lt_iff_toInt_lt.mpr h
  rw [unsignedAbs, ite_eq_left lt, negative_repr h, Int.toNat_of_nonneg (by omega)]

theorem unsigned_nonneg {c : Int64} (h : 0 ≤ c.toInt) :
    (c.toUInt64.toNat : Int) = c.toInt := by
  rw [positive_repr h, Int.toNat_of_nonneg h]

private theorem nonnegative_product (x k : UInt64) : 0 ≤ (x.toNat : Int) * k.toNat :=
  Int.mul_nonneg (by omega) (by omega)

theorem scaledFloor_eq (x k : UInt64) (c : Int64) (cap : UInt64) :
    scaledFloor x k c cap = if (x.toNat : Int) * k.toNat - c.toInt ≤ cap.toNat then
      some (UInt64.ofNat ((x.toNat : Int) * k.toNat - c.toInt).toNat) else none := by
  unfold scaledFloor
  split
  · rename_i le
    rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at le
    have mag : ((unsignedAbs c).toNat : Int) = -c.toInt := by
      by_cases eq : c = 0
      · subst c
        decide
      · rw [← Int64.toInt_inj, Int64.toInt_zero] at eq
        exact unsignedAbs_neg (by omega)
    rw [mulAddExact_eq, mag, ← Int.sub_eq_add_neg]
  · rename_i pos
    rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at pos
    rw [mulSubExact_eq, unsigned_nonneg (by omega : 0 ≤ c.toInt), classifyProduct]
    by_cases neg : (x.toNat : Int) * k.toNat - c.toInt < 0
    · have le : (x.toNat : Int) * k.toNat - c.toInt ≤ cap.toNat := by omega
      rw [ite_eq_left neg, ite_eq_left le, Int.toNat_eq_zero.mpr (Int.le_of_lt neg)]
      rfl
    · rw [ite_eq_right neg]
      by_cases ok : (x.toNat : Int) * k.toNat - c.toInt ≤ cap.toNat <;> simp only [ok, ↓reduceIte]

theorem scaledTop_eq (x k : UInt64) (c : Int64) (cap : UInt64) :
    scaledTop x k c cap = classifyProduct cap ((x.toNat : Int) * k.toNat + c.toInt) := by
  unfold scaledTop
  split
  · rename_i neg
    rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at neg
    rw [mulSubExact_eq, unsignedAbs_neg neg, Int.sub_eq_add_neg, Int.neg_neg]
  · rename_i nonneg
    rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at nonneg
    have := nonnegative_product x k
    have valid : ¬ (x.toNat : Int) * k.toNat + c.toInt < 0 := by omega
    rw [mulAddExact_eq, unsigned_nonneg (by omega : 0 ≤ c.toInt), classifyProduct,
      ite_eq_right valid]
    by_cases ok : (x.toNat : Int) * k.toNat + c.toInt ≤ cap.toNat <;> simp only [ok, ↓reduceIte]

/-- A floor above the maximum is contradictory. -/
def applyFloor (put : UInt64 → Cut) : Option UInt64 → Cut
  | some word => put word
  | none => .conflict

/-- A negative upper bound is contradictory. A bound above the
maximum leaves every representable value available. -/
def applyTop (put : UInt64 → Cut) : MulSub → Cut
  | .belowZero => .conflict
  | .inRange word => put word
  | .aboveMax => .accept none

variable {r : Range} {cap : UInt64} {put : UInt64 → Cut}

theorem applyFloor_exact (lo : 0 ≤ r.lo) (order : r.lo ≤ r.hi)
    (hi : r.hi ≤ cap.toNat) (write : ∀ w : UInt64, w ≤ cap → put w = cutLow r w.toNat)
    (x k : UInt64) (c : Int64) :
    applyFloor put (scaledFloor x k c cap) =
      cutLow r ((x.toNat : Int) * k.toNat - c.toInt) := by
  rw [scaledFloor_eq]
  let z := (x.toNat : Int) * k.toNat - c.toInt
  by_cases fits : z ≤ cap.toNat
  · have bound := cap.toNat_lt
    have exact : (UInt64.ofNat z.toNat).toNat = z.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have ok : UInt64.ofNat z.toNat ≤ cap := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [ite_eq_left fits, applyFloor, write _ ok, exact]
    by_cases nonneg : 0 ≤ z
    · rw [Int.toNat_of_nonneg nonneg]
    · change cutLow r (z.toNat : Int) = cutLow r z
      have zero : z.toNat = 0 := by omega
      rw [zero, Int.natCast_zero, cutLow, cutLow]
      have top : ¬ r.hi < 0 := by omega
      have bottom : ¬ r.lo < 0 := by omega
      have high : ¬ r.hi < z := by omega
      have low : ¬ r.lo < z := by omega
      rw [ite_eq_right top, ite_eq_right bottom, ite_eq_right high, ite_eq_right low]
  · have bad : r.hi < z := by omega
    rw [ite_eq_right fits, applyFloor, cutLow, ite_eq_left bad]

theorem applyTop_exact (lo : 0 ≤ r.lo) (order : r.lo ≤ r.hi)
    (hi : r.hi ≤ cap.toNat) (write : ∀ w : UInt64, w ≤ cap → put w = cutHigh r w.toNat)
    (x k : UInt64) (c : Int64) :
    applyTop put (scaledTop x k c cap) =
      cutHigh r ((x.toNat : Int) * k.toNat + c.toInt) := by
  rw [scaledTop_eq, classifyProduct]
  let z := (x.toNat : Int) * k.toNat + c.toInt
  by_cases neg : z < 0
  · have bad : z < r.lo := by omega
    rw [ite_eq_left neg, applyTop, cutHigh, ite_eq_left bad]
  rw [ite_eq_right neg]
  by_cases fits : z ≤ cap.toNat
  · have bound := cap.toNat_lt
    have exact : (UInt64.ofNat z.toNat).toNat = z.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have ok : UInt64.ofNat z.toNat ≤ cap := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [ite_eq_left fits, applyTop, write _ ok, exact, Int.toNat_of_nonneg (Int.le_of_not_gt neg)]
  · have full : ¬ z < r.hi := by omega
    have ok : ¬ z < r.lo := by omega
    rw [ite_eq_right fits, applyTop, cutHigh, ite_eq_right ok, ite_eq_right full]

/-- The maximum signed endpoint has the same nonnegative value after widening. -/
def signedCap (w : UInt8) := (Int64.ofInt (upperI w)).toUInt64

theorem signedCap_eq (w : UInt8) : ((signedCap w).toNat : Int) = upperI w := by
  have pos : 0 ≤ (Int64.ofInt (upperI w)).toInt := by
    rw [upperI_exact]
    have := widths w
    omega
  exact (unsigned_nonneg pos).trans (upperI_exact w)

theorem cap_signed {w : UInt8} {v : UInt64} (fits : v ≤ signedCap w) :
    v.toInt64.toInt = (v.toNat : Int) := by
  rw [UInt64.le_iff_toNat_le] at fits
  have := signedCap_eq w
  have := widths w
  exact to_signed (by omega)

end Blood.Prove.Stamped
