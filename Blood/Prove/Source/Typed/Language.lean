import Blood.Prove.Source.Locals
import Blood.Surface.Syntax

/-! Core for typed interpretations of first-order compiler functions.
A vocabulary supplies primitive signatures. A separate interpretation
supplies their meanings, including any imported function bodies.
All name resolution, evaluation order, bindings and control flow are
shared by every vocabulary. -/
namespace Blood.Prove.Source.Typed
open Blood.Surface (Ty)

/-- Primitive signatures and their spelling in Blood. -/
structure Language where
  /-- Types available in these functions. -/
  Kind : Type
  /-- Render a type, including qualifications. -/
  spell : Kind → Ty
  /-- Boolean expressions control branches. -/
  truth : Kind
  /-- Unsigned indices control ranges. -/
  size : Kind
  /-- Constants, indexed by result type. -/
  Const : Kind → Type
  /-- One input. -/
  Unary : Kind → Kind → Type
  /-- Two inputs, evaluated left to right. -/
  Binary : Kind → Kind → Kind → Type
  /-- First-order functions with explicit formal and result types. -/
  Call : List (String × Kind) → Kind → Type
  /-- Callee name in the module. -/
  name : {args : List (String × Kind)} → {k : Kind} → Call args k → String
  /-- A record constructor supplies the source head and uses named fields
  in the order of its formal arguments. Ordinary calls use positional arguments. -/
  recordHead : {args : List (String × Kind)} → {k : Kind} → Call args k → Option Surface.Expr :=
    fun _ => none
  /-- Element and collection types for vector comprehensions. -/
  Collection : Kind → Kind → Type := fun _ _ => Empty
  /-- Ordered patterns, indexed by subject and introduced bindings. -/
  Pattern : Kind → List (String × Kind) → Type
  /-- Literal, enum member or other constant. -/
  constant : {k : Kind} → Const k → Surface.Expr
  /-- One operand with its syntax already determined. -/
  unary : {a b : Kind} → Unary a b → Surface.Expr → Surface.Expr
  /-- Neither operand is omitted from the syntax. -/
  binary : {a b c : Kind} → Binary a b c → Surface.Expr → Surface.Expr → Surface.Expr
  /-- Surface form of a binding pattern. -/
  pattern : {k : Kind} → {Δ : List (String × Kind)} → Pattern k Δ → Surface.Expr

/-- A lexical scope, innermost binding first. -/
abbrev Language.Scope (L : Language) := List (String × L.Kind)

/-- Possible meanings of a vocabulary. A failed primitive evaluates to
none. A failed pattern tries the next arm instead. -/
structure Meaning (L : Language) where
  /-- Denotation of each operand or result type. -/
  Value : L.Kind → Type
  /-- Read a conditional. -/
  test : Value L.truth → Bool
  /-- Reify a Boolean result. -/
  boolean : Bool → Value L.truth
  /-- Read a range bound. -/
  bound : Value L.size → Nat
  /-- Form an index under an already evaluated upper bound. -/
  index : Nat → Value L.size
  /-- Literal values. -/
  constant : {k : L.Kind} → L.Const k → Value k
  /-- Include partial reads and calls. -/
  unary : {a b : L.Kind} → L.Unary a b → Value a → Option (Value b)
  /-- Include partial indexing, binary calls and arithmetic. -/
  binary : {a b c : L.Kind} → L.Binary a b c → Value a → Value b → Option (Value c)
  /-- A typed call receives the entire argument environment. -/
  invoke : {args : L.Scope} → {k : L.Kind} → L.Call args k →
    Environment Value args → Option (Value k)
  /-- Match a pattern and return its bindings in lexical order. -/
  select : {k : L.Kind} → {Δ : L.Scope} → L.Pattern k Δ → Value k → Option (Environment Value Δ)
  /-- Construct a vector once all elements have evaluated successfully. -/
  collect : {a b : L.Kind} → L.Collection a b → List (Value a) → Value b
  /-- Read a vector in iteration order, once per traversal. -/
  elements : {a b : L.Kind} → L.Collection a b → Value b → List (Value a)

variable {L : Language}

/-- The environment of a scope under a particular interpretation. -/
abbrev Meaning.Env (M : Meaning L) := Environment M.Value

/-- Introduce all pattern bindings at the head of the enclosing scope. -/
def prepend {K : Type} {V : K → Type} {Γ : List (String × K)} :
    {Δ : List (String × K)} → Environment V Δ → Environment V Γ → Environment V (Δ ++ Γ)
  | [], _, env => env
  | _ :: _, locals, env => (locals.1, prepend locals.2 env)

/-- Preserve whether the author supplied a type on a local declaration. -/
inductive Annotation where
  /-- Unannotated let. -/
  | infer
  /-- The written type is exactly the type of the initializer. -/
  | explicit
deriving DecidableEq

/-- Add a type only at an explicit declaration. -/
def Annotation.apply (note : Annotation) (ty : Ty) : Option Ty :=
  match note with
  | .infer => none
  | .explicit => some ty

mutual
/-- Every variable carries a proof of lookup. Expressions are pure.
Early returns and iteration are handled by the surrounding statement. -/
inductive Term (L : Language) : L.Scope → L.Kind → Type where
  /-- Lexical read. -/
  | var {Γ n k} (ref : Ref n k Γ) : Term L Γ k
  /-- Literal. -/
  | lit {Γ k} (v : L.Const k) : Term L Γ k
  /-- Apply a unary primitive. -/
  | one {Γ a b} (op : L.Unary a b) (x : Term L Γ a) : Term L Γ b
  /-- Apply a strict binary primitive. -/
  | two {Γ a b c} (op : L.Binary a b c) (x : Term L Γ a) (y : Term L Γ b) : Term L Γ c
  /-- All formal arguments have exactly one well-typed actual. -/
  | call {Γ Δ k} (f : L.Call Δ k) (args : Actuals L Γ Δ) : Term L Γ k
  /-- Evaluate the second operand only if the first one holds. -/
  | both {Γ} (x y : Term L Γ L.truth) : Term L Γ L.truth
  /-- Evaluate the second operand only if the first one fails. -/
  | either {Γ} (x y : Term L Γ L.truth) : Term L Γ L.truth
  /-- Evaluate one alternative. -/
  | choose {Γ k} (cond : Term L Γ L.truth) (yes no : Term L Γ k) : Term L Γ k
  /-- A let-bound expression inside a branch or a match arm. -/
  | bind {Γ a b} (name : String) (note : Annotation) (init : Term L Γ a)
      (body : Term L ((name, a) :: Γ) b) : Term L Γ b
  /-- Pattern test without any bindings. -/
  | isTag {Γ k} (x : Term L Γ k) (p : L.Pattern k []) : Term L Γ L.truth
  /-- The success arm has access to every binding. -/
  | ifLet {Γ k t Δ} (x : Term L Γ k) (p : L.Pattern k Δ)
      (yes : Term L (Δ ++ Γ) t) (no : Term L Γ t) : Term L Γ t
  /-- Ordered pattern match. -/
  | casesOf {Γ k t} (x : Term L Γ k) (arms : Choices L Γ k t) : Term L Γ t
  /-- A first hit exits the range with a value. The fallback is lazy. -/
  | first {Γ k} (name : String) (lo hi : Term L Γ L.size)
      (test : Term L ((name, L.size) :: Γ) L.truth)
      (value : Term L ((name, L.size) :: Γ) k) (fallback : Term L Γ k) : Term L Γ k
  /-- A vector comprehension with the range index bound only in its item. -/
  | rangeMap {Γ k t} (name : String) (kind : L.Collection k t)
      (lo hi : Term L Γ L.size) (item : Term L ((name, L.size) :: Γ) k) : Term L Γ t
  /-- A pure predicate captures the caller and binds one borrowed element. -/
  | any {Γ k t} (name : String) (kind : L.Collection k t) (xs : Term L Γ t)
      (test : Term L ((name, k) :: Γ) L.truth) : Term L Γ L.truth

/-- All branches share the result type, each with a separate scope. -/
inductive Choices (L : Language) : L.Scope → L.Kind → L.Kind → Type where
  /-- Exhaustion fails if reached. -/
  | nil {Γ k t} : Choices L Γ k t
  /-- Try one pattern, then fall through to the rest on mismatch. -/
  | cons {Γ k t Δ} (p : L.Pattern k Δ) (body : Term L (Δ ++ Γ) t)
      (rest : Choices L Γ k t) : Choices L Γ k t
  /-- A failed guard continues at the next arm in the original scope. -/
  | guarded {Γ k t Δ} (p : L.Pattern k Δ) (test : Term L (Δ ++ Γ) L.truth)
      (body : Term L (Δ ++ Γ) t) (rest : Choices L Γ k t) : Choices L Γ k t

/-- Actual operands of a call evaluated in the same caller scope. -/
inductive Actuals (L : Language) : L.Scope → L.Scope → Type where
  /-- End of the argument list. -/
  | nil {Γ} : Actuals L Γ []
  /-- Supply the first formal, then the remaining ones. -/
  | cons {Γ name k Δ} (arg : Term L Γ k) (rest : Actuals L Γ Δ) :
      Actuals L Γ ((name, k) :: Δ)
end

variable {Γ : L.Scope} {k t : L.Kind}

/-- Read a local by name only after proving it resolves at this type. -/
def localValue [DecidableEq L.Kind] (name : String)
    (ok : (resolve name k Γ).isSome = true := by decide) : Term L Γ k :=
  .var ((resolve name k Γ).get ok)

end Blood.Prove.Source.Typed
