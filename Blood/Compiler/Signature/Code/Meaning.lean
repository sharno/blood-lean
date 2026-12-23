import Blood.Compiler.Signature.Code.Language

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)

/-- Literal evaluation in the result's exact type. -/
def literal : {k : Kind} → Literal k → Value k
  | _, .flag b => b
  | _, .zero => 0
  | _, .one => 1
  | _, .two => 2
  | _, .emptyPaths => []
  | _, .ordering o => o

/-- Lengths and projections of the current operands. -/
def unary : {x y : Kind} → Unary x y → Value x → Option (Value y)
  | _, _, .neg, b => some (!b)
  | _, _, .len, xs => some xs.length
  | _, _, .count, xs => some xs.length
  | _, _, .reserve, _ => some []
  | _, _, .height, xs => some xs.length
  | _, _, .input, p => some p.input
  | _, _, .steps, p => some p.steps

/-- Checked arithmetic and reads. Step equality is a partial call,
while the derived comparator is represented by the constructor order. -/
def binary (eq : Equality) : {x y z : Kind} → Binary x y z → Value x → Value y → Option (Value z)
  | _, _, _, .eq, x, y | _, _, _, .same, x, y => some (decide (x = y))
  | _, _, _, .ne, x, y | _, _, _, .other, x, y => some (decide (x ≠ y))
  | _, _, _, .lt, x, y | _, _, _, .earlier, x, y => some (decide (x < y))
  | _, _, _, .gt, x, y => some (decide (x > y))
  | _, _, _, .le, x, y => some (decide (x ≤ y))
  | _, _, _, .index, stack, i => stack[i]?
  | _, _, _, .ge, x, y => some (decide (x ≥ y))
  | _, _, _, .add, x, y => if x + y < 2^64 then some (x + y) else none
  | _, _, _, .sub, x, y => if y ≤ x then some (x - y) else none
  | _, _, _, .div, x, y => if y = 0 then none else some (x / y)
  | _, _, _, .get, ps, i => ps[i]?
  | _, _, _, .step, xs, i => xs[i]?
  | _, _, _, .equal, x, y => eq x y
  | _, _, _, .stepCmp, x, y => some (compare x y)
  | _, _, _, .cmp, x, y | _, _, _, .compareSize, x, y => some (compare x y)

/-- Ordered matching on the constructor, with none indicating a mismatch. -/
def select : {k : Kind} → {Δ : Scope} → Pattern k Δ → Value k → Option (Environment Value Δ)
  | _, _, .order tag, actual => if actual = tag then some () else none
  | _, _, .rest, _ => some ()
  | _, _, .element, x => if x = .element then some () else none
  | _, _, .deref, x => if x = .deref then some () else none

/-- The same observations apply throughout the query library. -/
abbrev meaning (eq : Equality) (lib : Calls) : Meaning language where
  Value := Value
  test := id
  boolean := id
  index := id
  bound := id
  constant := literal
  unary := unary
  binary := binary eq
  invoke := lib
  collect := Empty.elim
  elements := Empty.elim
  select := select

/-- The only hypothesis used by the equality scans. It is discharged
by the checked method of compiler/ir/facts.blood. -/
def Exact (eq : Equality) := ∀ x y, eq x y = some (decide (x = y))

end Blood.Compiler.Signature.Code
