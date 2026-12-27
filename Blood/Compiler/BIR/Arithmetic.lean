import Blood.Compiler.BIR.Wire.Operators
import Blood.Compiler.Schema

namespace Blood.Compiler.BIR

/-- A failed runtime check is observable. Violating a requirement on a
specialized instruction gives no result, including no trap. -/
inductive Guard where
  /-- The runtime handles a failure. -/
  | runtime
  /-- The optimizer relies on a proof of success. -/
  | required
deriving DecidableEq

/-- A binary instruction retains both its word policy and the status
of a possible runtime check. -/
structure Arithmetic where
  /-- Underlying scalar operation. -/
  op : Binary
  /-- Checked or modular. -/
  mode : Overflow
  /-- Residual obligation on the path to this instruction. -/
  guard : Guard
deriving DecidableEq

/-- No-wrap, in-range and nonzero variants must establish definedness
at their own program point. In particular a wrap cannot be used to
justify a no-wrap instruction. -/
def wordOp (mode : Overflow) : Wire.Binary → Option Arithmetic
  | .addChecked => some ⟨.add, .checked, .runtime⟩
  | .subChecked => some ⟨.sub, .checked, .runtime⟩
  | .mulChecked => some ⟨.mul, .checked, .runtime⟩
  | .divChecked => some ⟨.div, .checked, .runtime⟩
  | .remChecked => some ⟨.rem, .checked, .runtime⟩
  | .shlChecked => some ⟨.shl, .checked, .runtime⟩
  | .shrChecked => some ⟨.shr, .checked, .runtime⟩
  | .addNoWrap => some ⟨.add, .checked, .required⟩
  | .subNoWrap => some ⟨.sub, .checked, .required⟩
  | .mulNoWrap => some ⟨.mul, .checked, .required⟩
  | .divNonZero => some ⟨.div, .checked, .required⟩
  | .remNonZero => some ⟨.rem, .checked, .required⟩
  | .shlInRange => some ⟨.shl, .checked, .required⟩
  | .shrInRange => some ⟨.shr, .checked, .required⟩
  | .addWrap => some ⟨.add, .wrap, .runtime⟩
  | .subWrap => some ⟨.sub, .wrap, .runtime⟩
  | .mulWrap => some ⟨.mul, .wrap, .runtime⟩
  | .shlWrap => some ⟨.shl, .wrap, .runtime⟩
  | .shrWrap => some ⟨.shr, .wrap, .runtime⟩
  | .bitAnd => some ⟨.bitAnd, mode, .runtime⟩
  | .bitOr => some ⟨.bitOr, mode, .runtime⟩
  | .bitXor => some ⟨.bitXor, mode, .runtime⟩
  | .gt => some ⟨.gt, mode, .runtime⟩
  | .eq | .ne | .lt | .le | .ge | .mulHigh | .rotateRight | .rotateLeft |
    .floatAdd | .floatSub | .floatMul | .floatDiv | .floatRem | .clmul => none

end Blood.Compiler.BIR
