import Blood.Prove.Numeric.Primitives
import Blood.Prove.Interval.Transfer

namespace Blood.Prove.Numeric
open Interval

/-- Convert mathematical endpoints into a machine record. This operation
can truncate, so each use in a result theorem also proves a round trip. -/
def USpan.pack (r : Span) : USpan :=
  ⟨UInt64.ofNat r.lo, UInt64.ofNat r.hi⟩

@[simp] theorem USpan.pack_math (s : USpan) : USpan.pack s.math = s := by
  simp [pack, math]

/-- Every word is at most the ceiling used in the mathematical model. -/
theorem word_bound (x : UInt64) : x.toNat ≤ ceiling :=
  Nat.le_sub_one_of_lt x.toNat_lt

theorem word_exact {n : Nat} (ok : n ≤ ceiling) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold ceiling at ok; omega)]

theorem narrow_ok {n : Nat} (ok : n ≤ ceiling) : narrow n = some (UInt64.ofNat n) := by
  exact ite_eq_left (by unfold ceiling at ok; omega)

theorem USpan.math_pack {s : Span} (left : s.lo ≤ ceiling) (right : s.hi ≤ ceiling) :
    (pack s).math = s := by
  simp only [pack, math, word_exact left, word_exact right]

/-- Transport an entire optional result. The bound is needed only for
a present result and can depend on the inputs of the operation. -/
theorem output_exact {s : Option Span} (ok : ∀ r, s = some r → r.Good ceiling) :
    (s.map USpan.pack).map USpan.math = s := by
  cases h : s with
  | none => rfl
  | some r =>
    obtain ⟨lo, hi⟩ := ok r h
    exact congrArg some (USpan.math_pack (Nat.le_trans lo hi) hi)

theorem USpan.good {s : USpan} (order : s.lo ≤ s.hi) : s.math.Good ceiling :=
  ⟨UInt64.le_iff_toNat_le.mp order, word_bound _⟩

theorem cap_good {s : Span} {cap : UInt64} (ok : s.Good cap.toNat) : s.Good ceiling :=
  ⟨ok.1, Nat.le_trans ok.2 (word_bound cap)⟩

/-- The source computes sat_add_u via a wrapping sum and a comparison. -/
def satAddU (a b : UInt64) : UInt64 :=
  let s := a + b
  if s < a then UInt64.ofNat ceiling else s

/-- The source computes sat_sub_u by guarding subtraction. -/
def satSubU (a b : UInt64) : UInt64 := if a < b then 0 else a - b

theorem satAddU_eq (a b : UInt64) : (satAddU a b).toNat = satAdd a.toNat b.toNat := by
  simp only [satAddU, satAdd, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  split
  · exact word_exact (Nat.le_refl _)
  · exact UInt64.toNat_add _ _

theorem satSubU_eq (a b : UInt64) : (satSubU a b).toNat = satSub a.toNat b.toNat := by
  rw [satSub_eq, satSubU]
  split
  · rename_i lt
    exact (UInt64.toNat_zero.trans (Nat.sub_eq_zero_of_le
      (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt))).symm)
  · rename_i le
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
      (Nat.le_of_not_gt (mt UInt64.lt_iff_toNat_lt.mpr le)))

/-- The one-word decrement in a nonempty comparison or remainder range. -/
theorem pred_exact {x : UInt64} (pos : 0 < x.toNat) : (x - 1).toNat = x.toNat - 1 := by
  have le : (1 : UInt64) ≤ x := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]
    omega
  rw [UInt64.toNat_sub_of_le x 1 le, UInt64.toNat_one]

end Blood.Prove.Numeric
