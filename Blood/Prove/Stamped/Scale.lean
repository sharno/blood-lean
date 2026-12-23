import Blood.Prove.Stamped.Check
import Blood.Prove.Signed.Multiply

namespace Blood.Prove.Stamped
open Numeric

/-- The high endpoint is tested before either checked multiplication.
On an inverted input the low product can still fail. -/
def scaleU (w : UInt8) (lo hi : UInt64) (factor : Nat) : Option (Option Span) := do
  if hi.toNat * factor ≤ upperU w then
    let a ← narrow (lo.toNat * factor)
    let b ← narrow (hi.toNat * factor)
    return some (.unsigned w a b)
  else return none

/-- Positive scaling, with identity on a unit factor even for floats. -/
def scaleExact (s : Span) (factor : Int64) : Option (Option Span) :=
  if factor < 1 then some none
  else if factor = 1 then some (some s)
  else match s with
    | .unsigned w lo hi => scaleU w lo hi factor.toInt.toNat
    | .signed w lo hi => some (signedPair w (checkedMul lo factor) (checkedMul hi factor))
    | .float32 .. | .float64 .. => some none

private theorem scaleU_exact {w : UInt8} {lo hi : UInt64} (factor : Nat)
    (order : lo.toNat ≤ hi.toNat) :
    scaleU w lo hi factor = some (Range.mk ⟨.unsigned, w⟩
      (lo.toNat * factor : Nat) (hi.toNat * factor : Nat)).check := by
  unfold scaleU
  split
  · rename_i fits
    exact unsigned_pair (Nat.mul_le_mul_right factor order) fits
  · rename_i tooBig
    have overflow : ¬(Range.mk ⟨.unsigned, w⟩
        (lo.toNat * factor : Nat) (hi.toNat * factor : Nat)).Good := by
      simp only [Range.Good, Format.hi]
      omega
    rw [Range.check, ite_eq_right overflow]
    rfl

variable {s out : Span} {r : Range} {factor : Int64}

/-- An ordered input justifies checking the larger unsigned product
only. All successful products fit the original stamp. -/
theorem scale_eval (decoded : s.decode = some r) (good : r.Good) :
    scaleExact s factor =
      some (if factor.toInt < 1 then none else (r.scale factor.toInt).check) := by
  simp only [scaleExact, Int64.lt_iff_toInt_lt, Int64.toInt_one]
  split
  · rfl
  · rename_i pos
    split
    · rename_i unit
      have one : r.scale factor.toInt = r := by simp [unit, Range.scale]
      rw [one, (check_exact.mpr ⟨good, decoded⟩)]
    · have nonneg : 0 ≤ factor.toInt := by omega
      cases s <;> simp only [Span.decode, Option.some.injEq, reduceCtorEq] at decoded
      · subst r
        have order := Int.ofNat_le.mp good.2.1
        simp only [scaleU_exact _ order]
        simp only [Range.scale, Int.natCast_mul, Int.toNat_of_nonneg nonneg]
      · subst r
        simp only [checkedMul_exact, signedPair_exact _
          (Int.mul_le_mul_of_nonneg_right good.2.1 nonneg)]
        rfl

theorem scale_exact (decoded : s.decode = some r) (good : r.Good) :
    scaleExact s factor = some (some out) ↔
      1 ≤ factor.toInt ∧ (∀ x, r.Holds x → r.fmt.Fits (x * factor.toInt)) ∧
        out.decode = some (r.scale factor.toInt) := by
  rw [scale_eval decoded good, Option.some.injEq]
  split
  · rename_i bad
    simp [Int.not_le.mpr bad]
  · rename_i positive
    rw [check_exact, scale_iff good (by omega), and_iff_right (Int.le_of_not_gt positive)]

theorem scale_float (float : s.decode = none) (factor : Int64) :
    scaleExact s factor = some (if factor = 1 then some s else none) := by
  cases s <;> simp only [Span.decode, reduceCtorEq] at float <;>
    simp only [scaleExact] <;> split <;> split <;> first | rfl | subst factor; contradiction

end Blood.Prove.Stamped
