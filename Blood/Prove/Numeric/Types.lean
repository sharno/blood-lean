import Blood.Prove.Stamped.Basic
import Blood.Surface.Parse
import Blood.Prove.Witness.Offsets
import Blood.Prove.Numeric.Bounds
import Blood.Prove.Interval.Division

/-! A typed interpretation of expressions in the numeric verifier.
An elaborated term consumes a frame of exactly its free variables.
The outer Option records a failed primitive. An inner Option is an
ordinary Blood value, including an intentional rejection by the verifier. -/
namespace Blood.Prove.Numeric
open Interval

/-- The unrefined range record has two words. Inverted ranges are
allowed as inputs to the functions that explicitly reject them. -/
structure USpan where
  /-- First endpoint. -/
  lo : UInt64
  /-- Last endpoint. -/
  hi : UInt64
deriving DecidableEq, Repr

/-- Interpret the record as mathematical endpoints. -/
def USpan.math (s : USpan) : Span := ⟨s.lo.toNat, s.hi.toNat⟩

/-- Types resolved in the verifier namespace. -/
inductive Kind where
  /-- A truth value. -/
  | bool
  /-- An integer width. -/
  | byte
  /-- A signed word. -/
  | sint
  /-- An unsigned word. -/
  | uint
  /-- An unsigned interval. -/
  | span
  /-- An interval tagged with its family and width. -/
  | tagged
  /-- Refinement of one span by disequality. -/
  | neResult
  /-- Refinement of two spans by an inequality. -/
  | tightening
  /-- Proof status for an overflow check. -/
  | verdict
  /-- An arithmetic operator. -/
  | arithmetic
  /-- Division or remainder. -/
  | division
  /-- One of the six comparisons. -/
  | comparison
  /-- Strict or saturating transfer. -/
  | policy
  /-- Strict or inclusive comparison. -/
  | bound
  /-- Full signed difference before narrowing. -/
  | delta
  /-- Pair of optional order refinements. -/
  | ordered
  /-- Classification of an affine expression. -/
  | mulSub
  /-- Product split into two machine words. -/
  | wide
  /-- An optional payload. -/
  | maybe (payload : Kind)
  /-- Two values, used as a combined dispatch key. -/
  | pair (first second : Kind)
deriving DecidableEq, Repr

/-- The concrete runtime type determined by a resolved type. -/
@[reducible] def Kind.Value : Kind → Type
  | .bool => Bool
  | .byte => UInt8
  | .sint => Int64
  | .uint => UInt64
  | .span => USpan
  | .tagged => Stamped.Span
  | .neResult => Stamped.NeResult
  | .tightening => Stamped.TightenResult
  | .verdict => Stamped.Verdict
  | .arithmetic => Arith
  | .division => Division
  | .comparison => Comparison
  | .policy => Policy
  | .bound => Witness.Bound
  | .delta => Witness.ExactDelta
  | .ordered => OrderedTighten
  | .mulSub => MulSub
  | .wide => WideProduct
  | .maybe k => Option k.Value
  | .pair a b => a.Value × b.Value

/-- The closed type environment used to resolve function signatures. -/
def kind : Surface.Ty → Option Kind
  | .named "bool" => some .bool
  | .named "u8" => some .byte
  | .named "i64" => some .sint
  | .named "u64" => some .uint
  | .named "UnsignedSpan" => some .span
  | .named "Span" => some .tagged
  | .named "NeResult" => some .neResult
  | .named "TightenResult" => some .tightening
  | .named "WrapVerdict" => some .verdict
  | .named "UnsignedArithOp" => some .arithmetic
  | .named "UnsignedDivOp" => some .division
  | .named "CmpOp" => some .comparison
  | .named "UnsignedArithPolicy" => some .policy
  | .named "BoundKind" => some .bound
  | .named "ExactDelta" => some .delta
  | .named "OrderedTighten" => some .ordered
  | .named "MulSub" => some .mulSub
  | .app "Option" t => (kind t).map .maybe
  | .pair a b => do return .pair (← kind a) (← kind b)
  | .named _ | .app .. | .app2 .. | .slice _ | .mutable _ | .moving _ | .unit => none

/-- Ordered types for every accessible variable, closest first. -/
abbrev Context := List (String × Kind)

/-- A well-typed lexical frame. -/
abbrev Frame : Context → Type
  | [] => Unit
  | (_, k) :: rest => k.Value × Frame rest

/-- The meaning of an expression in a fixed context. -/
abbrev Code (Γ : Context) (k : Kind) := Frame Γ → Option k.Value

/-- Inferred type bundled with the code for that type. -/
structure Term (Γ : Context) where
  /-- The inferred type tag. -/
  type : Kind
  /-- A typed action. -/
  run : Code Γ type

variable {Γ : Context} {k a b r : Kind}

/-- Require a particular type, preserving the evidence from elaboration. -/
def Term.expect (term : Term Γ) (t : Kind) : Option (Code Γ t) :=
  if eq : term.type = t then some (eq ▸ term.run) else none

/-- A value independent of the stack. -/
def literal (t : Kind) (value : t.Value) : Term Γ :=
  ⟨t, fun _ => some value⟩

/-- Resolve a variable to a typed stack projection. -/
def resolve (name : String) : (scope : Context) → Option (Term scope)
  | [] => none
  | (head, t) :: rest => do
    if name = head then return ⟨t, fun frame => some frame.1⟩
    let earlier ← resolve name rest
    return ⟨earlier.type, fun frame => earlier.run frame.2⟩

/-- Lift a typed partial primitive over one operand. -/
def unary (input : Code Γ a) (result : Kind)
    (op : a.Value → Option result.Value) : Term Γ :=
  ⟨result, fun frame => (input frame).bind op⟩

/-- Strict left-to-right application. Short-circuit operators are
elaborated as branches and never call this function. -/
def binary (left : Code Γ a) (right : Code Γ b) (result : Kind)
    (op : a.Value → b.Value → Option result.Value) : Term Γ :=
  ⟨result, fun frame => do op (← left frame) (← right frame)⟩

/-- Exactly the selected arm is evaluated in the original frame. -/
def branch (test : Code Γ .bool) (yes no : Code Γ k) : Term Γ :=
  ⟨k, fun frame => do if ← test frame then yes frame else no frame⟩

/-- The callee has its own frame. Its parameter names cannot refer
to any locals from the caller. -/
structure Header where
  /-- Simple name in the verifier namespace. -/
  name : String
  /-- The parameter names and types in source order. -/
  params : Context
  /-- The return type. -/
  result : Kind
deriving DecidableEq, Repr

/-- An implementation of a known signature. -/
abbrev Header.Body (h : Header) := Code h.params h.result

/-- A callable definition in the current module. -/
structure Procedure where
  /-- The resolved signature. -/
  header : Header
  /-- Code with exactly those inputs and return type. -/
  body : header.Body

/-- Resolve a parsed signature and reject duplicate parameter names. -/
def header (decl : Surface.Function) : Option Header := do
  let params ← decl.params.mapM fun (name, type) => do return (name, ← kind type)
  guard (decide (params.map Prod.fst).Nodup)
  return ⟨decl.name, params, ← kind decl.result⟩

end Blood.Prove.Numeric
