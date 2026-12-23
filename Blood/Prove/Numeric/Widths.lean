import Blood.Prove.Numeric.Guard

namespace Blood.Prove.Numeric

/-- The verifier's fields are words even when the source records a
larger width. Zero is a separate case representing just zero. -/
def width (bits : UInt8) := min bits.toNat 64

/-- Largest unsigned integer at the selected width. -/
def upperU (bits : UInt8) : Nat := 2 ^ width bits - 1

/-- Largest signed integer, with a zero bound also for width zero. -/
def upperI (bits : UInt8) : Int := 2 ^ (width bits - 1) - 1

/-- Smallest signed integer, with a zero bound also for width zero. -/
def lowerI (bits : UInt8) : Int :=
  if width bits = 0 then 0 else -(2 ^ (width bits - 1))

/-- The three bounds all fit their physical representation. -/
theorem widths (bits : UInt8) :
    upperU bits ≤ Interval.ceiling ∧ 0 ≤ upperI bits ∧ upperI bits < 2^63 ∧
    -(2^63) ≤ lowerI bits ∧ lowerI bits ≤ 0 := by
  have n := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.min_le_right bits.toNat 64)
  have m := Nat.pow_le_pow_right (n := 2) (by decide) (show width bits - 1 ≤ 63 from
    Nat.sub_le_sub_right (Nat.min_le_right _ 64) 1)
  have p := Nat.pow_pos (n := width bits - 1) (show (0:Nat) < 2 by decide)
  simp only [upperU, upperI, lowerI, Interval.ceiling]
  change 2 ^ width bits ≤ 2 ^ 64 at n
  have eq : (2 : Int) ^ (width bits - 1) = ((2 ^ (width bits - 1) : Nat) : Int) := by
    simp
  rw [eq]
  split <;> omega

/-- An integer interpreted as a two's-complement unsigned word. -/
theorem repr_sign (x : Int64) :
    (x.toUInt64.toNat : Int) = if x.toInt < 0 then x.toInt + 2^64 else x.toInt := by
  have signed : x.toInt = if 2 * x.toUInt64.toNat < 2 ^ 64 then (x.toUInt64.toNat : Int)
      else (x.toUInt64.toNat : Int) - 2 ^ 64 :=
    BitVec.toInt_eq_toNat_cond x.toBitVec
  have lt := x.toUInt64.toNat_lt
  split at signed <;> split <;> omega

theorem positive_repr {x : Int64} (pos : 0 ≤ x.toInt) : x.toUInt64.toNat = x.toInt.toNat := by
  have eq := repr_sign x
  rw [ite_eq_right (Int.not_lt.mpr pos)] at eq
  omega

/-- Unsigned subtraction from zero also works for the most negative offset,
where negation inside a signed register would fail. -/
theorem negative_repr {x : Int64} (neg : x.toInt < 0) :
    (0 - x.toUInt64).toNat = (-x.toInt).toNat := by
  have eq := repr_sign x
  rw [ite_eq_left neg] at eq
  have lo := Int64.le_toInt x
  rw [UInt64.toNat_sub, UInt64.toNat_zero, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  omega

theorem upperU_exact (bits : UInt8) :
    (UInt64.ofNat (upperU bits)).toNat = upperU bits := word_exact (widths bits).1

theorem upperI_exact (bits : UInt8) :
    (Int64.ofInt (upperI bits)).toInt = upperI bits := by
  have := widths bits
  apply Int64.toInt_ofInt_of_le <;> omega

theorem lowerI_exact (bits : UInt8) :
    (Int64.ofInt (lowerI bits)).toInt = lowerI bits := by
  have := widths bits
  apply Int64.toInt_ofInt_of_le <;> omega

/-- Translate an unsigned endpoint, using the magnitude of a negative
offset without negating a signed word. -/
def shiftU (v : UInt64) (off : Int64) (bits : UInt8) : UInt64 :=
  let out := if off ≥ 0 then satAddU v off.toUInt64 else satSubU v (0 - off.toUInt64)
  let cap := UInt64.ofNat (upperU bits)
  if out > cap then cap else out

/-- Translate a signed endpoint and clamp to its recorded width. -/
def shiftI (v off : Int64) (bits : UInt8) : Int64 :=
  let out := satAddI v off
  let hi := Int64.ofInt (upperI bits)
  let lo := Int64.ofInt (lowerI bits)
  if out > hi then hi else if out < lo then lo else out

theorem shiftU_exact (v : UInt64) (off : Int64) (bits : UInt8) :
    (shiftU v off bits).toNat = min (upperU bits) ((v.toNat : Int) + off.toInt).toNat := by
  have bound := (widths bits).1
  simp only [shiftU, gt_iff_lt, ge_iff_le, Int64.le_iff_toInt_le, Int64.toInt_zero,
    UInt64.lt_iff_toNat_lt, upperU_exact]
  split
  · rename_i h
    have sum := (satAddU_eq v off.toUInt64).trans
      (Interval.satAdd_eq (word_bound v) (word_bound off.toUInt64))
    rw [positive_repr h] at sum
    rw [sum]
    split <;> simp only [sum, upperU_exact] <;> omega
  · rename_i h
    have mag := negative_repr (Int.lt_of_not_ge h)
    simp only [satSubU_eq, Interval.satSub_eq, mag]
    split <;> simp only [satSubU_eq, Interval.satSub_eq, mag, upperU_exact] <;> omega

theorem shiftI_exact (v off : Int64) (bits : UInt8) :
    (shiftI v off bits).toInt =
      max (lowerI bits) (min (upperI bits) (v.toInt + off.toInt)) := by
  have := widths bits
  simp only [shiftI, gt_iff_lt, Int64.lt_iff_toInt_lt, satAddI_eq, upperI_exact, lowerI_exact]
  split <;> (try split) <;> simp only [upperI_exact, lowerI_exact, satAddI_eq] <;> omega

/-- Blood recognizes powers of two starting at two. -/
def isPower (k : Int64) : Bool :=
  if k < 2 then false else decide (k.toUInt64 &&& (k.toUInt64 - 1) = 0)

theorem isPower_exact (k : Int64) :
    isPower k = true ↔ 2 ≤ k.toInt ∧ k.toInt.toNat.isPowerOfTwo := by
  simp only [isPower, Int64.lt_iff_toInt_lt, show (2 : Int64).toInt = 2 by rfl]
  split
  · rename_i small
    simp [Int.not_le.mpr small]
  · rename_i upper
    have h : 2 ≤ k.toInt := Int.le_of_not_gt upper
    have eq := positive_repr (x := k) (by omega)
    rw [decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_zero, UInt64.toNat_and,
      pred_exact (by omega), eq, Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)]
    simp only [h, true_and]

end Blood.Prove.Numeric
