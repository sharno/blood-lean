import Blood.Scalar.Source
import Blood.Compiler.Arithmetic

/-! Agreement between source words and the actual concrete payload
machine. Comparison instructions are used separately for control flow. -/
namespace Blood.Scalar
open Blood.Compiler

/-- Match the policy carried by the checked instruction. -/
def Mode.code : Mode → Overflow
  | .checked => .checked
  | .wrap => .wrap

/-- The word-producing instructions in the graph. -/
def decodeOperator : Binary → Option Operator
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .div => some .div
  | .rem => some .rem
  | .shl => some .shl
  | .shr => some .shr
  | .bitAnd => some .bitAnd
  | .bitOr => some .bitOr
  | .bitXor => some .bitXor
  | .eq | .ne | .lt | .le | .gt | .ge => none

/-- An invalid subscript remembers its diagnostic site in the graph. -/
def Fault.trap (p : Compiler.Place) : Fault → Trap
  | .overflow => .overflow
  | .division => .zeroDivisor
  | .shift => .shift
  | .bounds => .bounds p

/-- Representation at the boundary between a source expression and an
imperative payload instruction. -/
def bits (p : Compiler.Place) : Result → Except Trap Nat
  | .ok n => .ok n.val
  | .error f => .error (f.trap p)

/-- Complete unsigned operator correspondence, including wrapping
subtraction, oversized shifts and trapping division in wrapping mode. -/
theorem operator_correct (mode : Mode) (x y : U64) (p : Compiler.Place)
    {op : Operator} {inst : Binary} (decoded : decodeOperator inst = some op) :
    inst.eval mode.code x.val y.val = bits p (op.eval mode x y) := by
  cases inst <;> simp only [decodeOperator, Option.some.injEq] at decoded <;>
    first | contradiction | subst op
  all_goals
    cases mode <;>
      simp only [Binary.eval, Mode.code, Compiler.unsigned, Compiler.narrow, Compiler.shift,
        Operator.eval, arithmetic, Scalar.shift, low, bits, Fault.trap]
  all_goals try first
    | rfl
    | (split <;> rfl)
    | (rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow x.isLt y.isLt)])
  rw [Fin.val_sub]
  have eq : x.val + modulus - y.val = 2^64 - y.val + x.val := by
    have := y.isLt
    unfold modulus
    omega
  rw [eq]

end Blood.Scalar
