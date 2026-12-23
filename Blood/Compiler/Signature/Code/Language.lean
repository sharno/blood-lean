import Blood.Compiler.Signature.Code.Types

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)

/-- The literal forms that occur in the queries. -/
inductive Literal : Kind → Type where
  /-- A boolean literal. -/
  | flag (value : Bool) : Literal .bool
  /-- The lower bound zero. -/
  | zero : Literal .size
  /-- One-element offset. -/
  | one : Literal .size
  /-- Division by two. -/
  | two : Literal .size
  /-- A new empty path vector. -/
  | emptyPaths : Literal .paths
  /-- A qualified member of std.Ordering. -/
  | ordering (value : Ordering) : Literal .order

/-- Single-argument observations. -/
inductive Unary : Kind → Kind → Type where
  /-- Logical negation. -/
  | neg : Unary .bool .bool
  /-- Number of steps. -/
  | len : Unary .steps .size
  /-- Number of entries. -/
  | count : Unary .paths .size
  /-- A fresh stack reserving space for n indices. -/
  | reserve : Unary .size .indices
  /-- Stack length. -/
  | height : Unary .indices .size
  /-- Argument number. -/
  | input : Unary .path .input
  /-- Projected path. -/
  | steps : Unary .path .steps

/-- Two-argument operations, including checked indexing. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Index equality. -/
  | eq : Binary .size .size .bool
  /-- Distinct lengths. -/
  | ne : Binary .size .size .bool
  /-- Strict comparison. -/
  | lt : Binary .size .size .bool
  /-- Greater length. -/
  | gt : Binary .size .size .bool
  /-- Inclusive comparison. -/
  | ge : Binary .size .size .bool
  /-- Inclusive upper bound. -/
  | le : Binary .size .size .bool
  /-- Access to a physical stack slot. -/
  | index : Binary .indices .size .size
  /-- Equal formal argument numbers. -/
  | same : Binary .input .input .bool
  /-- Distinct formal argument numbers. -/
  | other : Binary .input .input .bool
  /-- Compare formal argument numbers. -/
  | earlier : Binary .input .input .bool
  /-- Size addition. -/
  | add : Binary .size .size .size
  /-- Size subtraction. -/
  | sub : Binary .size .size .size
  /-- Size quotient. -/
  | div : Binary .size .size .size
  /-- Checked access to a step. -/
  | step : Binary .steps .size .step
  /-- Checked access to an entry. -/
  | get : Binary .paths .size .path
  /-- PathStep.eq, implemented by a Blood method. -/
  | equal : Binary .step .step .bool
  /-- PathStep.cmp, derived in Blood. -/
  | stepCmp : Binary .step .step .order
  /-- Ordinal comparison. -/
  | cmp : Binary .input .input .order
  /-- Length comparison. -/
  | compareSize : Binary .size .size .order

/-- Tag patterns. The matching rules use no implicit bindings. -/
inductive Pattern : Kind → Scope → Type where
  /-- One ordering case. -/
  | order (value : Ordering) : Pattern .order []
  /-- The remaining ordering cases. -/
  | rest : Pattern .order []
  /-- Slice or array element. -/
  | element : Pattern .step []
  /-- Borrowed pointee. -/
  | deref : Pattern .step []

private def ordering (o : Ordering) : Expr :=
  .field (.field (.var "std") "Ordering") (match o with
    | .lt => "Less"
    | .eq => "Equal"
    | .gt => "Greater")

private def method (x : Expr) (name : String) (y : Expr) : Expr :=
  .call (.field x name) (.cons y .nil)

/-- Maintain exact operator names and syntax independently of evaluation. -/
abbrev language : Language where
  Kind := Kind
  spell := spell
  truth := .bool
  size := .size
  Const := Literal
  Unary := Unary
  Binary := Binary
  Call := Call
  name := Call.name
  Pattern := Pattern
  constant := fun
    | .flag value => .var (if value then "true" else "false")
    | .zero => .number "0"
    | .one => .number "1"
    | .two => .number "2"
    | .emptyPaths => .vector .nil
    | .ordering o => ordering o
  unary := fun
    | .neg, e => .unary .not e
    | .reserve, e => .call (.field (.var "Vec") "with_capacity") (.cons e .nil)
    | .len, e | .count, e | .height, e => .call (.field e "len") .nil
    | .input, e => .field e "input"
    | .steps, e => .field e "steps"
  binary := fun
    | .eq, x, y | .same, x, y => .binary .eq x y
    | .ne, x, y | .other, x, y => .binary .ne x y
    | .lt, x, y | .earlier, x, y => .binary .lt x y
    | .gt, x, y => .binary .gt x y
    | .ge, x, y => .binary .ge x y
    | .le, x, y => .binary .le x y
    | .add, x, y => .binary .add x y
    | .sub, x, y => .binary .sub x y
    | .div, x, y => .binary .div x y
    | .step, x, y | .get, x, y | .index, x, y => .index x y
    | .equal, x, y => method x "eq" y
    | .stepCmp, x, y | .cmp, x, y | .compareSize, x, y => method x "cmp" y
  pattern := fun
    | .order o => ordering o
    | .rest => .var "_"
    | .element => .field (.field (.var "blood") "PathStep") "Element"
    | .deref => .field (.field (.var "blood") "PathStep") "Deref"

/-- Immutable operands, indexed by both scope and result type. -/
abbrev Term := Prove.Source.Typed.Term language

/-- Immutable functions with a checked formal scope. -/
abbrev Routine := Prove.Source.Typed.Function language

/-- Lexical variable reference, rejecting absent and shadowed bindings. -/
def read {Γ : Scope} {k : Kind} (name : String)
    (ok : (resolve name k Γ).isSome = true := by rfl) : Term Γ k :=
  .var ((resolve name k Γ).get ok)

end Blood.Compiler.Signature.Code
