import Blood.Prove.Interval.Transfer
import Blood.Prove.Interval.Division
import Blood.Compiler.Arithmetic
import Blood.LLVM.Eval

/-! Relate BIR range-transfer decisions to both the checked graph
semantics and the LLVM semantics. An accepted optimization must yield
a defined target result. Poison does not count as a source trap. -/
namespace Blood.Prove.Interval
open Compiler

/-- Arithmetic operation in a checked graph. -/
def Arith.cfg : Arith → Binary
  | .add => .add
  | .sub => .sub
  | .mul => .mul

/-- Corresponding LLVM arithmetic instruction. -/
def Arith.target : Arith → LLVM.Arith
  | .add => .add
  | .sub => .sub
  | .mul => .mul

/-- Division operation in a checked graph. -/
def Division.cfg : Division → Binary
  | .div => .div
  | .rem => .rem

/-- Division operation without any runtime guard. -/
def Division.target : Division → LLVM.Bin
  | .div => .udiv
  | .rem => .urem

variable {a b out : Span} {x y n : Nat} {op : Arith} {d : Division}

/-- Every nontrapping arithmetic step has the mathematical value and
conversely every fitting result is returned without trapping. -/
theorem checked_iff (word : x ≤ ceiling) :
    op.cfg.eval .checked x y = .ok n ↔ op.Fits ceiling x y ∧ op.value x y = n := by
  cases op <;>
    simp only [Arith.cfg, Binary.eval, unsigned, modulus, Arith.Fits, Arith.value,
      reduceCtorEq, false_implies, true_and, ceiling, true_implies] at * <;>
    split <;> simp only [Except.ok.injEq, reduceCtorEq, false_iff] <;> omega

private theorem sub_low (nonneg : y ≤ x) (upper : x - y ≤ ceiling) :
    (x + 2^64 - y) % 2^64 = x - y := by
  unfold ceiling at upper
  rw [show x + 2^64 - y = x - y + 2^64 by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- Under the no-wrap condition, neither a modular instruction nor a
no-unsigned-wrap instruction changes any bit of the mathematical result. -/
theorem nowrap (safe : op.Fits ceiling x y) :
    op.cfg.eval .wrap x y = .ok (op.value x y) ∧
    (LLVM.Bin.arith op.target .nuw).eval x y = some (op.value x y) ∧
    (LLVM.Bin.arith op.target .modular).eval x y = some (op.value x y) := by
  have small : op.value x y < 2^64 := Nat.lt_succ_of_le safe.2
  cases op with
  | add | mul =>
    simp only [Arith.value] at small
    simp [Arith.cfg, Arith.target, Arith.value, Binary.eval, unsigned, narrow, modulus,
      LLVM.Bin.eval, LLVM.Bin.valid, LLVM.Bin.value, LLVM.Arith.low, LLVM.Arith.overflow,
      Nat.mod_eq_of_lt small, small]
  | sub =>
    have ordered := safe.1 rfl
    have bits := sub_low ordered safe.2
    simp [Arith.cfg, Arith.target, Arith.value, Binary.eval, narrow, modulus,
      LLVM.Bin.eval, LLVM.Bin.valid, LLVM.Bin.value, LLVM.Arith.low, LLVM.Arith.overflow,
      bits, ordered]

/-- The strict test justifies eliminating the overflow branch on any
pair covered by the incoming facts, for checked and wrapping inputs alike. -/
theorem eliminate_overflow (ha : a.Good ceiling) (hb : b.Good ceiling)
    (accepted : arith op a b ceiling .strict = some out) (left : a.Holds x) (right : b.Holds y)
    (mode : Overflow) :
    ∃ result, op.cfg.eval mode x y = .ok result ∧
      (LLVM.Bin.arith op.target .nuw).eval x y = some result ∧ out.Holds result := by
  obtain ⟨all, rfl⟩ := (strict_exact ha.1 hb.1).mp accepted
  have fits := all x y left right
  obtain ⟨wrap, nuw, _⟩ := nowrap fits
  refine ⟨_, ?_, nuw, endpoint_bounds left right⟩
  cases mode with
  | wrap => exact wrap
  | checked => exact (checked_iff (Nat.le_trans left.2 ha.2)).mpr ⟨fits, rfl⟩

/-- A successful checked instruction can feed a later proof, even when
another input from the same interval would trap. -/
theorem returning_arithmetic (ha : a.Good ceiling) (hb : b.Good ceiling)
    (left : a.Holds x) (right : b.Holds y) (ran : op.cfg.eval .checked x y = .ok n) :
    Contains (arith op a b ceiling .saturating) n := by
  obtain ⟨fits, rfl⟩ := (checked_iff (Nat.le_trans left.2 ha.2)).mp ran
  exact surviving ha hb (Nat.le_refl _) left right fits

/-- A division or remainder can be emitted without a runtime guard
when the divisor's interval has a positive lower bound. -/
theorem eliminate_zero (positive : 0 < b.lo) (left : a.Holds x) (right : b.Holds y)
    (accepted : divRem d a b .strict = some out) (mode : Overflow) :
    ∃ result, d.cfg.eval mode x y = .ok result ∧
      d.target.eval x y = some result ∧ out.Holds result := by
  have pos := Nat.lt_of_lt_of_le positive right.1
  refine ⟨_, ?_, ?_, divRem_holds left right pos accepted⟩
  all_goals cases d <;> simp [Division.cfg, Division.target, Division.value, Binary.eval,
    LLVM.Bin.eval, LLVM.Bin.valid, LLVM.Bin.value, Nat.ne_of_gt pos]

/-- For quotients the strict transfer itself implies positivity. -/
theorem quotient_positive (left : a.Holds x) (right : b.Holds y)
    (accepted : divRem .div a b .strict = some out) : 0 < b.lo :=
  (divRem_some (op := .div) (policy := .strict) (Nat.le_trans left.1 left.2)
    (Nat.le_trans right.1 right.2)).mp (Option.isSome_iff_exists.mpr ⟨out, accepted⟩)

/-- A shift count strictly under the width is unchanged by masking.
Both logical shifts are defined on the target. -/
theorem eliminate_shift (word : x < 2^64) (counts : b.Holds y) (small : b.hi < 64)
    (mode : Overflow) :
    Binary.shl.eval mode x y = .ok ((x <<< y) % 2^64) ∧
    LLVM.Bin.shl.eval x y = some ((x <<< y) % 2^64) ∧
    Binary.shr.eval mode x y = .ok (x >>> y) ∧ LLVM.Bin.lshr.eval x y = some (x >>> y) := by
  have bound := Nat.lt_of_le_of_lt counts.2 small
  have shr := Nat.lt_of_le_of_lt (Nat.shiftRight_le x y) word
  cases mode <;> simp [Binary.eval, shift, narrow, modulus, LLVM.Bin.eval,
    LLVM.Bin.valid, LLVM.Bin.value, bound, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt shr]

end Blood.Prove.Interval
