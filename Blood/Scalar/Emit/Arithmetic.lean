import Blood.Scalar.Emit.Operations

namespace Blood.Scalar.Emit
open Blood.Prove.Interval Blood.LLVM.Residual
open Blood.Compiler (Binary)

variable {args : Args} {fs : Facts} {next : Next} {observe : Observe} {a b : Num}
  {op : Arith} {lhs rhs : Nat}

/-- A failed intrinsic check agrees with the checked graph's trap.
A successful one supplies exactly the fact used to update the continuation. -/
private theorem overflow_iff (wa : lhs ≤ ceiling) :
    op.target.overflow lhs rhs = false ↔ op.Fits ceiling lhs rhs := by
  cases op <;> simp [Arith.target, LLVM.Arith.overflow, Arith.Fits, Arith.value,
    ceiling] at * <;> omega

private theorem overflow_trap (fail : op.target.overflow lhs rhs = true) :
    op.cfg.eval .checked lhs rhs = .error .overflow := by
  cases op <;> simp [Arith.target, LLVM.Arith.overflow, Arith.cfg, Binary.eval,
    Compiler.unsigned, Compiler.modulus] at * <;> omega

private theorem low_eq (safe : op.Fits ceiling lhs rhs) :
    op.target.low lhs rhs = op.value lhs rhs := by
  have bits := (nowrap safe).2.2
  simpa only [LLVM.Bin.eval, LLVM.Bin.valid, ↓reduceIte, LLVM.Bin.value,
    Option.some.injEq] using bits

private theorem modular (op : Arith) (lhs rhs : Nat) :
    op.cfg.eval .wrap lhs rhs = .ok (op.target.low lhs rhs) ∧
    op.target.low lhs rhs < 2^64 := by
  cases op <;> exact ⟨rfl, Nat.mod_lt _ (by decide)⟩

/-- Correctness of the arithmetic lowering with path and interval reasoning.
The proof treats no-wrap, checked and modular operations separately. -/
theorem arithmetic_eval (valid : Holds args fs) (wa : a.eval args ≤ ceiling)
    (wb : b.eval args ≤ ceiling) (agree : Agrees args next observe) (mode : Mode) :
    (arithmetic fs mode op a b next).eval args =
      finishOp observe (op.cfg.eval mode.code (a.eval args) (b.eval args)) := by
  dsimp only [arithmetic]
  split
  · rename_i optimized
    have fits := noWrap_safe valid wa wb optimized
    have defined := (nowrap fits).2.1
    have value : op.cfg.eval mode.code (a.eval args) (b.eval args) =
        .ok (op.value (a.eval args) (b.eval args)) := by
      cases mode with
      | checked => exact (checked_iff wa).mpr ⟨fits, rfl⟩
      | wrap => exact (nowrap fits).1
    rw [value, finishOp, (instruction_eval defined).1]
    have eq : (Num.binary (.arith op.target .nuw) a b).eval args =
        op.value (a.eval args) (b.eval args) := low_eq fits
    exact agree.word (valid.afterArith wa wb fits eq) (Nat.lt_succ_of_le fits.2) eq
  cases mode with
  | wrap =>
    obtain ⟨value, fits⟩ := modular op (a.eval args) (b.eval args)
    simp only [Mode.code, value, finishOp]
    exact agree.word valid fits rfl
  | checked =>
    simp only [Plan.eval, Mode.code]
    split
    · rename_i flag
      rw [Test.eval] at flag
      rw [overflow_trap flag]
      rfl
    · rename_i flag
      rw [Test.eval] at flag
      have fits := (overflow_iff wa).mp (Bool.eq_false_iff.mpr flag)
      rw [(checked_iff wa).mpr ⟨fits, rfl⟩, finishOp]
      have eq : (Num.low op.target a b).eval args =
          op.value (a.eval args) (b.eval args) := low_eq fits
      exact agree.word (valid.afterArith wa wb fits eq) (Nat.lt_succ_of_le fits.2) eq

end Blood.Scalar.Emit
