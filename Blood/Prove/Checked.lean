/-! Wrapping operations and the signed overflow checks in Blood's verifier.
A successful check must agree with arithmetic in the integers, even when
the intermediate two's-complement operation wrapped. -/
namespace Blood.Prove

/-- Signed range of a Blood i64. -/
def Fits (x : Int) : Prop := -2^63 ≤ x ∧ x < 2^63

instance (x : Int) : Decidable (Fits x) :=
  inferInstanceAs (Decidable (-2^63 ≤ x ∧ x < 2^63))

theorem fits_word (a : Int64) : Fits a.toInt := ⟨a.le_toInt, a.toInt_lt⟩

theorem fits_bmod {x : Int} (h : Fits x) : x.bmod (2^64) = x := by
  apply Int.bmod_eq_of_le_mul_two <;> unfold Fits at h <;> omega

/-- Two i64 operands can only move the sum or difference by one modulus. -/
theorem wrap_once {x : Int} (lo : -2^64 ≤ x) (hi : x < 2^64) :
    x.bmod (2^64) = if x < -2^63 then x + 2^64 else
      if x < 2^63 then x else x - 2^64 := by
  split
  · have h : Fits (x + ↑(2^64 : Nat)) := by unfold Fits; omega
    have eq := fits_bmod h
    rw [Int.add_bmod_right] at eq
    exact eq
  split
  · exact fits_bmod (by unfold Fits; omega)
  · have h : Fits (x - ↑(2^64 : Nat)) := by unfold Fits; omega
    have eq := fits_bmod h
    rw [Int.sub_bmod_right] at eq
    exact eq

/-- The sign-bit check used by both witness_add_i64 and add_i64. -/
def checkedAdd (a b : Int64) : Option Int64 :=
  let s := a + b
  if decide (a ≥ 0) == decide (b ≥ 0) && decide (s ≥ 0) != decide (a ≥ 0) then none
  else some s

/-- A successful checked addition has the exact mathematical value, and
every representable mathematical sum passes the check. -/
theorem checkedAdd_eq (a b s : Int64) :
    checkedAdd a b = some s ↔ s.toInt = a.toInt + b.toInt := by
  have bounds := fits_word a
  have bounds' := fits_word b
  have result := fits_word s
  unfold Fits at *
  have wrap := Int64.toInt_add a b
  rw [wrap_once (by omega) (by omega)] at wrap
  unfold checkedAdd
  simp only [ge_iff_le, Int64.le_iff_toInt_le, Int64.toInt_zero, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_decide]
  split <;> simp only [reduceCtorEq, false_iff, Option.some.injEq, ← Int64.toInt_inj] <;>
    omega

end Blood.Prove
