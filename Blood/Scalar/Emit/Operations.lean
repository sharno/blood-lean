import Blood.Scalar.Emit.Guards
import Blood.Scalar.Operators

/-! Lowering to the residual language keeps LLVM's partial operations
separate from branches that invoke Blood's trap handlers. Each continuation
learns facts only after the corresponding guard has succeeded. -/
namespace Blood.Scalar.Emit
open Blood.Prove.Interval Blood.LLVM.Residual
open Blood.LLVM (Answer Bin)
open Blood.Compiler (Binary Trap)

/-- The rest of a program receiving the current facts and a symbolic word. -/
abbrev Next := Facts → Num → Plan

/-- What the remaining source program computes from a successful value. -/
abbrev Observe := U64 → Option Answer

/-- A continuation can inspect values but cannot depend on register
names or other details of their representation. -/
def Agrees (args : Args) (next : Next) (observe : Observe) : Prop :=
  ∀ {fs : Facts} {n : Num} {v : U64}, Holds args fs → n.eval args = v.val →
    (next fs n).eval args = observe v

/-- Return immediately on the first source trap. -/
def finish (k : Observe) : Result → Option Answer
  | .ok v => k v
  | .error .division => some .division
  | .error .overflow => some .overflow
  | .error .shift => some .shift
  | .error .bounds => some .bounds

/-- Observation of a single checked-body instruction. -/
def finishOp (k : Observe) : Except Trap Nat → Option Answer
  | .ok v => k (low v)
  | .error .zeroDivisor => some .division
  | .error .overflow => some .overflow
  | .error .shift => some .shift
  | .error (.bounds _) => some .bounds
  | .error .explicit => none

/-- A raw LLVM binary instruction, including its definedness obligation. -/
def instruction (op : Bin) (a b : Num) (next : Num → Plan) : Plan :=
  .require (.valid op a b) (next (.binary op a b))

/-- Choose between a proved nowrap operation, an explicit overflow
intrinsic and the modular variant of the instruction. -/
def arithmetic (fs : Facts) (mode : Mode) (op : Arith) (a b : Num) (next : Next) : Plan :=
  let proceed := fun v => next (afterArith fs op a b v) v
  if noWrap fs a b op then instruction (.arith op.target .nuw) a b proceed
  else match mode with
    | .checked =>
      .branch (.overflow op.target a b) (.stop .overflow) (proceed (.low op.target a b))
    | .wrap => instruction (.arith op.target .modular) a b (next fs)

/-- Check a divisor unless nonzero evidence is already available. -/
def divide (fs : Facts) (op : Division) (a b : Num) (next : Next) : Plan :=
  let success := instruction op.target a b fun v => next (afterDivision fs op a b v) v
  if positive fs b then success
  else .branch (.cmp .eq b (.lit 0)) (.stop .division) success

/-- Direction of a logical shift. -/
inductive Direction where
  /-- Left, discarding the high bits. -/
  | left
  /-- Right with zero filling. -/
  | right

/-- LLVM instruction for a logical shift. -/
def Direction.target : Direction → Bin
  | .left => .shl
  | .right => .lshr

/-- Graph instruction for a logical shift. -/
def Direction.cfg : Direction → Binary
  | .left => .shl
  | .right => .shr

/-- Checked shifts retain a guard unless the count is proven in range.
Wrapping shifts mask the count before reaching LLVM. -/
def shift (fs : Facts) (mode : Mode) (d : Direction) (a b : Num) (next : Next) : Plan :=
  let success := fun count => instruction d.target a count (next fs)
  match mode with
  | .checked =>
    if (bounds b fs).hi < 64 then success b
    else .branch (.cmp .uge b (.lit 64)) (.stop .shift) (success b)
  | .wrap => instruction .bitAnd b (.lit 63) success

/-- All binary expression forms, including the three total bitwise operations. -/
def binary (fs : Facts) (mode : Mode) (a b : Num) (next : Next) : Operator → Plan
  | .add => arithmetic fs mode .add a b next
  | .sub => arithmetic fs mode .sub a b next
  | .mul => arithmetic fs mode .mul a b next
  | .div => divide fs .div a b next
  | .rem => divide fs .rem a b next
  | .shl => shift fs mode .left a b next
  | .shr => shift fs mode .right a b next
  | .bitAnd => instruction .bitAnd a b (next fs)
  | .bitOr => instruction .bitOr a b (next fs)
  | .bitXor => instruction .xor a b (next fs)

variable {args : Args} {fs : Facts} {next : Next} {observe : Observe}
  {a b result : Num} {n : Nat}

theorem Agrees.word (agree : Agrees args next observe) (valid : Holds args fs)
    (fits : n < 2^64) (eq : result.eval args = n) :
    (next fs result).eval args = observe (low n) := by
  apply agree valid
  exact eq.trans (Nat.mod_eq_of_lt fits).symm

/-- The checked-body viewpoint and source viewpoint give the same
observable result for a decoded scalar operator. -/
theorem finish_operator (mode : Mode) (u v : U64) {inst : Binary} {op : Operator}
    (decoded : decodeOperator inst = some op) :
    finishOp observe (inst.eval mode.code u.val v.val) = finish observe (op.eval mode u v) := by
  rw [operator_correct mode u v (Compiler.temp 0) decoded]
  cases op.eval mode u v with
  | error f => cases f <;> rfl
  | ok w =>
    have idWord : low w.val = w := Fin.ext (Nat.mod_eq_of_lt w.isLt)
    exact congrArg observe idWord

/-- Relate the partial target semantics to the explicit require node. -/
theorem instruction_eval {op : Bin} {k : Num → Plan}
    (ok : op.eval (a.eval args) (b.eval args) = some n) :
    (instruction op a b k).eval args = (k (.binary op a b)).eval args ∧
      (Num.binary op a b).eval args = n := by
  unfold LLVM.Bin.eval at ok
  split at ok <;> try contradiction
  rename_i good
  cases ok
  exact ⟨by simp [instruction, Plan.eval, Test.eval, good], rfl⟩

end Blood.Scalar.Emit
