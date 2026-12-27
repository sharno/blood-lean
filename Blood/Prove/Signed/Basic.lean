import Blood.Prove.Checked

/-! Arithmetic at the boundary of the signed word range in
compiler/prove/kernel.blood. Terms of type Int64 model the wrapping
operations. The specifications use unbounded Int. -/
namespace Blood.Prove

/-- An integer interpreted as a two's-complement unsigned word. -/
theorem repr_sign (x : Int64) :
    (x.toUInt64.toNat : Int) = if x.toInt < 0 then x.toInt + 2^64 else x.toInt := by
  have signed : x.toInt = if 2 * x.toUInt64.toNat < 2 ^ 64 then (x.toUInt64.toNat : Int)
      else (x.toUInt64.toNat : Int) - 2 ^ 64 :=
    BitVec.toInt_eq_toNat_cond x.toBitVec
  have lt := x.toUInt64.toNat_lt
  split at signed <;> split <;> omega

/-- Return the unique representation when a mathematical integer fits. -/
def represent (x : Int) : Option Int64 :=
  if Fits x then some (Int64.ofInt x) else none

theorem represent_some {x : Int} {s : Int64} :
    represent x = some s ↔ s.toInt = x := by
  unfold represent
  split
  · rename_i fits
    rw [Option.some.injEq, ← Int64.toInt_inj, Int64.toInt_ofInt, fits_bmod fits, eq_comm]
  · simp only [reduceCtorEq, false_iff]
    intro eq
    subst x
    exact ‹¬ Fits _› (fits_word s)

theorem represent_none {x : Int} : represent x = none ↔ ¬ Fits x := by
  simp [represent]

theorem represent_exact {v : Option Int64} {x : Int}
    (spec : ∀ s, v = some s ↔ s.toInt = x) : v = represent x := by
  have same (s) : v = some s ↔ represent x = some s := (spec s).trans represent_some.symm
  cases hv : v with
  | some s => exact ((same s).mp hv).symm
  | none =>
    cases hr : represent x with
    | none => rfl
    | some s => have := (same s).mpr hr; rw [hv] at this; contradiction

theorem checkedAdd_exact (a b : Int64) :
    checkedAdd a b = represent (a.toInt + b.toInt) :=
  represent_exact (checkedAdd_eq a b)

/-- The sign of a difference can change relative to the minuend
through overflow only when the input signs differ. -/
def subWraps (a b out : Int64) : Bool :=
  decide (a ≥ 0) != decide (b ≥ 0) && decide (a ≥ 0) != decide (out ≥ 0)

/-- The subtraction test used by sub_i64. -/
def checkedSub (a b : Int64) : Option Int64 :=
  let d := a - b
  if subWraps a b d then none else some d

theorem checkedSub_eq (a b d : Int64) :
    checkedSub a b = some d ↔ d.toInt = a.toInt - b.toInt := by
  have bounds := fits_word a
  have bounds' := fits_word b
  have result := fits_word d
  unfold Fits at *
  have wrap := Int64.toInt_sub a b
  rw [wrap_once (by omega) (by omega)] at wrap
  unfold checkedSub subWraps
  simp only [ge_iff_le, Int64.le_iff_toInt_le, Int64.toInt_zero, Bool.and_eq_true,
    bne_iff_ne, ne_eq, decide_eq_decide]
  split <;> simp only [reduceCtorEq, false_iff, Option.some.injEq, ← Int64.toInt_inj] <;>
    omega

theorem checkedSub_exact (a b : Int64) :
    checkedSub a b = represent (a.toInt - b.toInt) :=
  represent_exact (checkedSub_eq a b)

/-- Clamp on detecting that wrapping moved the sum in the wrong direction. -/
def satAddI (a b : Int64) : Int64 :=
  let s := a + b
  if b ≥ 0 && s < a then Int64.maxValue
  else if b < 0 && s > a then Int64.minValue
  else s

theorem satAddI_eq (a b : Int64) :
    (satAddI a b).toInt = max (-(2^63)) (min (2^63 - 1) (a.toInt + b.toInt)) := by
  have ha := fits_word a
  have hb := fits_word b
  unfold Fits at *
  have wrap := Int64.toInt_add a b
  rw [wrap_once (by omega) (by omega)] at wrap
  simp only [satAddI, ge_iff_le, gt_iff_lt, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt,
    Int64.toInt_zero, Bool.and_eq_true, decide_eq_true_eq]
  split
  · rw [Int64.toInt_maxValue]
    omega
  split
  · rw [Int64.toInt_minValue]
    omega
  omega

/-- The signed quotient of a word by any integer of magnitude at least
two is itself representable, even if the dividend is the minimum word. -/
theorem tdiv_fits {n : Int64} {d : Int} (large : 1 < d.natAbs) :
    Fits (n.toInt.tdiv d) := by
  have hn := fits_word n
  have bound : (n.toInt.tdiv d).natAbs < 2^63 := by
    rw [Int.natAbs_tdiv]
    change n.toInt.natAbs / d.natAbs < 2^63
    by_cases h : n.toInt.natAbs = 0
    · rw [h, Nat.zero_div]
      decide
    have := Nat.div_lt_self (Nat.pos_of_ne_zero h) large
    unfold Fits at hn
    omega
  unfold Fits
  omega

/-- Truncating machine division agrees with unbounded division except
for the exceptional divisors, handled by every caller. -/
theorem tdiv_eq (a b : Int64) (nz : b.toInt ≠ 0) (neg : b.toInt ≠ -1) :
    (a / b).toInt = a.toInt.tdiv b.toInt := by
  rw [Int64.toInt_div]
  apply fits_bmod
  by_cases unit : b.toInt = 1
  · rw [unit, Int.tdiv_one]
    exact fits_word a
  exact tdiv_fits (by omega)

end Blood.Prove
