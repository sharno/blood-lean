import Blood.Compiler.Infer.Unify.Model
import Blood.Prove.Source.Typed.Control.Fallible

namespace Blood.Compiler.Infer.Unify.Source
open Prove.Source (Environment Ref)
open Prove.Source.Typed (Language Meaning)
open Occurs (State)

/-- Types visible to the unifier. The result of a fallible call is
separate from its error payload and from ordinary unit. -/
inductive Kind where
  /-- A conditional. -/
  | bool
  /-- A vector offset. -/
  | size
  /-- A unification variable. -/
  | var
  /-- A body type. -/
  | ty
  /-- The body type table. -/
  | types
  /-- Names interpreted by row_at. -/
  | sigs
  /-- Read, write or exact. -/
  | rel
  /-- Mutable inference state. -/
  | state
  /-- Mutable comparison cache. -/
  | memo
  /-- Saved undo offset. -/
  | mark
  /-- Unification diagnostic. -/
  | error
  /-- The effect of a unit-returning procedure that may fail. -/
  | outcome
deriving DecidableEq

/-- Names and types in their lexical order. -/
abbrev Scope := List (String × Kind)

/-- Parameter and local annotation spelling. -/
def spell : Kind → Surface.Ty
  | .bool => .named "bool"
  | .size => .named "u64"
  | .var => .named "blood.UVarId"
  | .ty => .named "blood.TyId"
  | .types => .named "blood.Types"
  | .sigs => .named "blood.Sigs"
  | .rel => .named "Rel"
  | .state => .named "InferTable"
  | .memo => .named "InferPairs"
  | .mark => .named "InferMark"
  | .error => .named "UnifyErr"
  | .outcome => .unit

/-- Runtime representation of each source type. -/
abbrev Value : Kind → Type
  | .bool => Bool
  | .size => Nat
  | .var => Var
  | .ty => TypeId
  | .types => List Ty
  | .sigs => Signatures
  | .rel => Types.Rel
  | .state => State
  | .memo => Memo
  | .mark => Mark
  | .error => UnifyErr
  | .outcome => Except UnifyErr Unit

/-- The two diagnostics with a common pair of type fields. -/
inductive Difference where
  /-- Ordinary mismatch. -/
  | type
  /-- Viewness mismatch. -/
  | view

/-- Tag used by both the constructor and the destructuring pattern. -/
def Difference.name : Difference → String
  | .type => "Mismatch"
  | .view => "ViewMismatch"

/-- Equality in the fast path compares IDs, not nodes. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Interned type equality. -/
  | same : Binary .ty .ty .bool

/-- Diagnose a pair of types or a cycle through a variable. -/
inductive Make : Scope → Kind → Type where
  /-- Initialize both fields of a fresh InferPairs from their defaults. -/
  | fresh : Make [] .memo
  /-- Expected and actual IDs, in that order. -/
  | diff (kind : Difference) : Make [("left", .ty), ("right", .ty)] .error
  /-- The variable and the offending type reside in different tables. -/
  | cycle : Make [("var", .var), ("ty", .ty)] .error

/-- A catch binds exactly the fields of its own tag. -/
inductive Pattern : Kind → Scope → Type where
  /-- Both comparison diagnostics rename the fields locally. -/
  | diff (kind : Difference) : Pattern .error [("l", .ty), ("r", .ty)]
  /-- The cycle arm uses field shorthand. -/
  | cycle : Pattern .error [("var", .var), ("ty", .ty)]

/-- A qualified constructor in a pattern or expression. -/
def diagnostic (tag : String) : Surface.Expr := .field (.var "UnifyErr") tag

/-- Primitive spelling and ordered record fields. -/
abbrev language : Language where
  Kind := Kind
  spell := spell
  truth := .bool
  size := .size
  Const := fun _ => Empty
  Unary := fun _ _ => Empty
  Binary := Binary
  Call := Make
  name := fun
    | .fresh => "InferPairs"
    | .diff k => k.name
    | .cycle => "Cycle"
  recordHead := fun
    | .fresh => some (.var "InferPairs")
    | .diff k => some (diagnostic k.name)
    | .cycle => some (diagnostic "Cycle")
  Pattern := Pattern
  pattern := fun
    | .diff k => .record (diagnostic k.name)
        (.cons "left" (.var "l") (.cons "right" (.var "r") .nil))
    | .cycle => .record (diagnostic "Cycle")
        (.cons "var" (.var "var") (.cons "ty" (.var "ty") .nil))
  constant := Empty.elim
  unary := Empty.elim
  binary := fun | .same, x, y => .binary .eq x y

/-- Expressions are indexed by both their scope and their result type. -/
abbrev Term := Prove.Source.Typed.Term language

/-- Resolve a name and its expected type before execution. -/
def read {Γ : Scope} {k : Kind} (n : String)
    (ok : (Prove.Source.resolve n k Γ).isSome = true := by rfl) : Term Γ k :=
  .var ((Prove.Source.resolve n k Γ).get ok)

/-- The mutable receiver lives in the caller's scope. -/
def dest {Γ : Scope} (ok : (Prove.Source.resolve "inf" Kind.state Γ).isSome = true := by rfl) :
    Ref "inf" Kind.state Γ := (Prove.Source.resolve "inf" Kind.state Γ).get ok

/-- The cache is a distinct mutable argument. -/
def seen {Γ : Scope} (ok : (Prove.Source.resolve "seen" Kind.memo Γ).isSome = true := by rfl) :
    Ref "seen" Kind.memo Γ := (Prove.Source.resolve "seen" Kind.memo Γ).get ok

/-- Rebuild the diagnostic or start a new cache. -/
def make {Γ : Scope} {k : Kind} : Make Γ k → Environment Value Γ → Option (Value k)
  | .fresh, () => some .fresh
  | .diff .type, (l, r, ()) => some (.mismatch l r)
  | .diff .view, (l, r, ()) => some (.viewMismatch l r)
  | .cycle, (v, t, ()) => some (.cycle v t)

/-- Wrong tags do not introduce any bindings. -/
def select {k : Kind} {Γ : Scope} : Pattern k Γ → Value k → Option (Environment Value Γ)
  | .diff .type, .mismatch l r | .diff .view, .viewMismatch l r => some (l, r, ())
  | .cycle, .cycle v t => some (v, t, ())
  | .diff .type, .viewMismatch .. | .diff .view, .mismatch .. | .diff _, .cycle ..
  | .cycle, .mismatch .. | .cycle, .viewMismatch .. => none

/-- Semantics of pure primitives. -/
abbrev meaning : Meaning language where
  Value := Value
  index := id
  test := id
  boolean := id
  bound := id
  constant := Empty.elim
  unary := Empty.elim
  binary := fun | .same, x, y => some (decide (x = y))
  invoke := make
  select := select
  collect := Empty.elim
  elements := Empty.elim

end Blood.Compiler.Infer.Unify.Source
