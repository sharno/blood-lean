import Blood.LLVM.Eval

/-! The residual program of a fixed LLVM definition. Register names,
labels and stack slots have disappeared. Every dynamic condition, including
the definedness of a no-wrap operation, is retained. -/
namespace Blood.LLVM.Residual
open Blood.Scalar

/-- Parameter values read by a residual computation. -/
structure Args where
  /-- First scalar, if supplied. -/
  x : Nat
  /-- Second scalar or slice index. -/
  y : Nat
  /-- Immutable allocation when the first argument is a slice. -/
  data : Option Slice

/-- Materialize the dynamic part of the entry arguments. -/
def inputs : (abi : ABI) → Inputs abi → Args
  | .unary, x => ⟨x.val, 0, none⟩
  | .binary, (x, y) => ⟨x.val, y.val, none⟩
  | .slice, (xs, i) => ⟨0, i.val, some xs⟩

/-- A memory read yields a word only for a valid subscript. -/
def Args.read (args : Args) (i : Nat) : Option Nat := do
  let xs ← args.data
  if h : i < xs.size then return (xs.read ⟨i, h⟩).val else none

/-- Numeric subexpressions. Each partial operation has a corresponding
guard in the residual control flow. -/
inductive Num where
  /-- Constant bits. -/
  | lit (n : Nat)
  /-- First word parameter. -/
  | x
  /-- Second word parameter or external index. -/
  | y
  /-- Logical size of the slice. -/
  | length
  /-- Ordinary binary word operation. -/
  | binary (op : Bin) (a b : Num)
  /-- Low bits of a checked arithmetic intrinsic. -/
  | low (op : Arith) (a b : Num)
  /-- Address arithmetic in word units. -/
  | offset (base delta : Num)
  /-- External memory read. -/
  | load (i : Num)
deriving DecidableEq, Repr

/-- Evaluate a fragment under the guards inserted by specialization.
Values outside those guards are never observable. -/
def Num.eval (args : Args) : Num → Nat
  | .lit n => n
  | .x => args.x
  | .y => args.y
  | .length => (args.data.map Slice.size).getD 0
  | .binary op a b => op.value (a.eval args) (b.eval args)
  | .low op a b => op.low (a.eval args) (b.eval args)
  | .offset base delta => base.eval args + delta.eval args
  | .load i => (args.read (i.eval args)).getD 0

/-- A dynamic obligation or branch test. -/
inductive Test where
  /-- The instruction is total on the checked inputs. -/
  | always
  /-- Boolean value of an integer comparison. -/
  | cmp (op : Pred) (a b : Num)
  /-- Status bit of an overflow intrinsic. -/
  | overflow (op : Arith) (a b : Num)
  /-- Definedness of an operation, including no-wrap assertions. -/
  | valid (op : Bin) (a b : Num)
  /-- A pointer may be at most one past the last element. -/
  | within (i : Num)
  /-- A load requires a strictly in-bounds address. -/
  | readable (i : Num)
deriving DecidableEq, Repr

/-- Check a dynamic requirement in the residual program. -/
def Test.eval (args : Args) : Test → Bool
  | .always => true
  | .cmp op a b => op.eval (a.eval args) (b.eval args)
  | .overflow op a b => op.overflow (a.eval args) (b.eval args)
  | .valid op a b => op.valid (a.eval args) (b.eval args)
  | .within i => args.data.any fun xs => decide (i.eval args ≤ xs.size)
  | .readable i => (args.read (i.eval args)).isSome

/-- The possible paths after specializing the static register and slot
lookups. A failed requirement is distinct from a runtime fault. -/
inductive Plan where
  /-- Return an i64. -/
  | ret (value : Num)
  /-- A concrete nonreturning handler. -/
  | stop (answer : Answer)
  /-- An LLVM operation is defined only if this succeeds. -/
  | require (test : Test) (next : Plan)
  /-- Choose a successor according to a retained branch condition. -/
  | branch (test : Test) (yes no : Plan)
deriving DecidableEq, Repr

/-- Evaluate one path under the supplied arguments. -/
def Plan.eval (args : Args) : Plan → Option Answer
  | .ret n => some (.value (n.eval args))
  | .stop reason => some reason
  | .require test next => if test.eval args then next.eval args else none
  | .branch test yes no => if test.eval args then yes.eval args else no.eval args

/-- Omit statically unconditional checks only. -/
def Plan.prepend (next : Plan) : Test → Plan
  | .always => next
  | guard => .require guard next

theorem Plan.prepend_eval (args : Args) (next : Plan) (test : Test) :
    (next.prepend test).eval args = if test.eval args then next.eval args else none := by
  cases test <;> rfl

end Blood.LLVM.Residual
