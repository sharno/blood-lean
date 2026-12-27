import Blood.Prove.Signed.Basic

namespace Blood.Prove.Witness

/-- How the left expression compares with the right expression. -/
inductive Bound where
  /-- Strict inequality. -/
  | strict
  /-- Weak inequality. -/
  | inclusive
deriving Repr, DecidableEq

/-- Keep the extra bit until the final conversion to a graph edge. -/
inductive ExactDelta where
  /-- A nonnegative difference. -/
  | nonNeg (amount : UInt64)
  /-- The magnitude of a negative difference. -/
  | neg (amount : UInt64)
  /-- The value -2^64 has no UInt64 magnitude. -/
  | belowMin
deriving Repr, DecidableEq

/-- Interpret an exact difference over the integers. -/
def ExactDelta.value : ExactDelta → Int
  | .nonNeg k => k.toNat
  | .neg mag => -(mag.toNat : Int)
  | .belowMin => -(2^64)

/-- Ordered subtraction gives an unsigned magnitude even across the sign bit. -/
def exactDelta (b a : Int64) (bound : Bound) : ExactDelta :=
  let strict := decide (bound = .strict)
  if b ≥ a then
    let diff := b.toUInt64 - a.toUInt64
    if !strict then .nonNeg diff
    else if diff > 0 then .nonNeg (diff - 1)
    else .neg 1
  else
    let mag := a.toUInt64 - b.toUInt64
    if !strict then .neg mag
    else if mag < (UInt64.ofNat (2^64 - 1)) then .neg (mag + 1)
    else .belowMin

private theorem magnitude {b a : Int64} (h : a ≤ b) :
    ((b.toUInt64 - a.toUInt64).toNat : Int) = b.toInt - a.toInt := by
  have := Int64.le_iff_toInt_le.mp h
  have x := repr_sign b
  have y := repr_sign a
  obtain ⟨alo, ahi⟩ := fits_word a
  obtain ⟨blo, bhi⟩ := fits_word b
  have au := a.toUInt64.toNat_lt
  have bu := b.toUInt64.toNat_lt
  rw [UInt64.toNat_sub]
  split at x <;> split at y <;> omega

theorem exactDelta_value (b a : Int64) (kind : Bound) :
    (exactDelta b a kind).value =
      b.toInt - a.toInt - (if kind = .strict then 1 else 0) := by
  have ab := (a.toUInt64 - b.toUInt64).toNat_lt
  have ba := (b.toUInt64 - a.toUInt64).toNat_lt
  unfold exactDelta
  by_cases h : a ≤ b
  · have diff := magnitude h
    simp only [ge_iff_le, h, ↓reduceIte]
    cases kind <;> simp only [decide_true, decide_false, reduceCtorEq, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    · split
      · rename_i positive
        rw [ExactDelta.value, UInt64.toNat_sub, UInt64.toNat_one]
        rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero] at positive
        omega
      · rename_i zero
        rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero] at zero
        rw [ExactDelta.value, UInt64.toNat_one]
        omega
    · rw [ExactDelta.value]
      omega
  · have mag := magnitude (b := a) (a := b) (by
      rw [Int64.le_iff_toInt_le] at h ⊢
      omega)
    simp only [ge_iff_le, h, ↓reduceIte]
    cases kind <;> simp only [decide_true, decide_false, reduceCtorEq, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    · have limit : (UInt64.ofNat (2^64 - 1)).toNat = 2^64 - 1 := by decide
      split
      · rename_i lt
        rw [UInt64.lt_iff_toNat_lt, limit] at lt
        rw [ExactDelta.value, UInt64.toNat_add, UInt64.toNat_one]
        omega
      · rename_i lo
        rw [UInt64.lt_iff_toNat_lt, limit] at lo
        rw [ExactDelta.value]
        omega
    · rw [ExactDelta.value]
      omega

/-- Magnitude in the unsigned word type, including the minimum signed value. -/
def unsignedAbs (x : Int64) := if x < 0 then 0 - x.toUInt64 else x.toUInt64

/-- Narrow only the final difference after applying strictness. -/
def ExactDelta.weight : ExactDelta → Option Int64
  | .nonNeg k => if k ≤ Int64.maxValue.toUInt64 then some k.toInt64 else none
  | .neg mag => if mag ≤ unsignedAbs Int64.minValue then some (-mag).toInt64 else none
  | .belowMin => none

theorem ExactDelta.weight_exact (d : ExactDelta) : d.weight = represent d.value := by
  cases d with
  | belowMin => rfl
  | nonNeg k =>
    have top : Int64.maxValue.toUInt64.toNat = 2^63 - 1 := by decide
    simp only [weight, value, UInt64.le_iff_toNat_le, top]
    split
    · symm
      rw [represent_some, ← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64,
        BitVec.toInt_eq_toNat_cond, UInt64.toNat_toBitVec]
      split <;> omega
    · exact (represent_none.mpr (by unfold Fits; omega)).symm
  | neg mag =>
    have limit : (unsignedAbs Int64.minValue).toNat = 2^63 := by decide
    simp only [weight, value, UInt64.le_iff_toNat_le, limit]
    split
    · symm
      rw [represent_some, ← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64,
        BitVec.toInt_eq_toNat_cond, UInt64.toNat_toBitVec, UInt64.toNat_neg]
      unfold UInt64.size
      split <;> omega
    · exact (represent_none.mpr (by unfold Fits; omega)).symm

/-- The verifier's graph constructor accepts exactly representable weights. -/
def edgeWeight (b a : Int64) (kind : Bound) := (exactDelta b a kind).weight

theorem edgeWeight_exact (b a w : Int64) (kind : Bound) :
    edgeWeight b a kind = some w ↔
      w.toInt = b.toInt - a.toInt - (if kind = .strict then 1 else 0) := by
  rw [edgeWeight, ExactDelta.weight_exact, exactDelta_value, represent_some]

end Blood.Prove.Witness
