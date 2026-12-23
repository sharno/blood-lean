import Blood.Prove.Numeric.Words

namespace Blood.Prove.Numeric
open Interval

theorem subtract_ok {x y : UInt64} (le : y ≤ x) : subtract x y = some (x - y) := by
  exact ite_eq_right (mt UInt64.lt_iff_toNat_lt.mp (Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp le)))

/-- The right side of a source disjunction includes a partial division. -/
def testProduct (x y cap : UInt64) : Option Bool :=
  if decide (x = 0) then some true
  else (divide cap x).bind fun v => some (decide (y ≤ v))

theorem testProduct_eq (x y cap : UInt64) :
    testProduct x y cap = some (safeMul x.toNat y.toNat cap.toNat) := by
  simp only [testProduct, divide, safeMul, decide_eq_true_eq]
  by_cases h : x = 0
  · subst x
    simp
  · have nz : x.toNat ≠ 0 := by
      intro zero
      exact h (UInt64.toNat_inj.mp zero)
    simp [h, nz, UInt64.le_iff_toNat_le, UInt64.toNat_div]

/-- Short-circuiting also protects the two guard subtractions.
The second uses the ordering invariant of both input ranges. -/
def testStrict (a b : USpan) (cap : UInt64) : Arith → Option Bool
  | .add => if decide (a.hi ≤ cap) then
      (subtract cap a.hi).bind fun d => some (decide (b.hi ≤ d))
    else some false
  | .sub => if decide (a.lo ≥ b.hi) then
      (subtract a.hi b.lo).bind fun d => some (decide (d ≤ cap))
    else some false
  | .mul => testProduct a.hi b.hi cap

theorem testStrict_eq {a b : USpan} (ha : a.math.lo ≤ a.math.hi) (hb : b.math.lo ≤ b.math.hi)
    (cap : UInt64) (op : Arith) :
    testStrict a b cap op = some (allows a.math b.math cap.toNat op) := by
  cases op with
  | mul => exact testProduct_eq ..
  | add =>
    by_cases h : a.hi ≤ cap
    · rw [testStrict, ite_eq_left (decide_eq_true h), subtract_ok h, Option.bind_some]
      simp only [allows, USpan.math, UInt64.le_iff_toNat_le,
        UInt64.toNat_sub_of_le _ _ h, UInt64.le_iff_toNat_le.mp h, decide_true, Bool.true_and]
      rfl
    · simp [testStrict, allows, USpan.math, h, mt UInt64.le_iff_toNat_le.mpr h]
  | sub =>
    by_cases h : b.hi ≤ a.lo
    · have le : b.lo ≤ a.hi :=
        UInt64.le_iff_toNat_le.mpr (Nat.le_trans hb
          (Nat.le_trans (UInt64.le_iff_toNat_le.mp h) ha))
      rw [testStrict, ite_eq_left (decide_eq_true h), subtract_ok le, Option.bind_some]
      simp only [allows, USpan.math, ge_iff_le, UInt64.le_iff_toNat_le,
        UInt64.toNat_sub_of_le _ _ le, UInt64.le_iff_toNat_le.mp h, decide_true, Bool.true_and]
      rfl
    · simp [testStrict, allows, USpan.math, ge_iff_le, h, mt UInt64.le_iff_toNat_le.mpr h]

/-- Checked endpoint operation in the positive branch. -/
def calcWord (x y : UInt64) : Arith → Option UInt64
  | .add => narrow (x.toNat + y.toNat)
  | .sub => subtract x y
  | .mul => narrow (x.toNat * y.toNat)

/-- Any accepted operand pair gives the mathematical result at machine width. -/
theorem calcWord_eq {x y cap : UInt64} {op : Arith}
    (fits : op.Fits cap.toNat x.toNat y.toNat) :
    calcWord x y op = some (UInt64.ofNat (op.value x.toNat y.toNat)) := by
  have word := Nat.le_trans fits.2 (word_bound cap)
  cases op with
  | add | mul => exact narrow_ok word
  | sub =>
    have le := fits.1 rfl
    simp [calcWord, subtract, Arith.value, UInt64.lt_iff_toNat_lt, Nat.not_lt.mpr le,
      UInt64.ofNat_sub le]

end Blood.Prove.Numeric
