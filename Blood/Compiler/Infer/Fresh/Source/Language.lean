import Blood.Compiler.Infer.Occurs.Machine
import Blood.Prove.Source.Typed.Control.Fallible

namespace Blood.Compiler.Infer.Fresh.Source
open Prove.Source (Environment Ref resolve)
open Occurs (State)
open Prove.Source.Typed (Language Meaning)

/-- Only this diagnostic can arise for an inference row. -/
inductive Unsupported where
  /-- A malformed construct at the whole-site location. -/
  | malformed
deriving DecidableEq

/-- Types of the constructor, lookups and their intermediate expressions. -/
inductive Kind where
  /-- Predicate. -/
  | bool
  /-- Index before narrowing to a variable ordinal. -/
  | size
  /-- Union rank. -/
  | rank
  /-- Mutable inference columns and scratch. -/
  | state
  /-- Mutable body type table. -/
  | types
  /-- Mutable interner, supplied by the linked implementation. -/
  | index
  /-- Opaque expectation and its location. -/
  | origin
  /-- Projection of a source site. -/
  | site
  /-- General or constrained literal. -/
  | kind
  /-- Index in the variable table. -/
  | var
  /-- Physical type ID. -/
  | ty
  /-- Type passed to the interner. -/
  | node
  /-- One union-find row. -/
  | slot
  /-- The malformed signature diagnostic. -/
  | error
  /-- Fallible interning result. -/
  | outcome
  /-- Variable and type returned together. -/
  | pair
deriving DecidableEq

/-- Each result and local annotation retains its original qualification. -/
def spell : Kind → Surface.Ty
  | .bool => .named "bool"
  | .size => .named "u64"
  | .rank => .named "u8"
  | .state => .named "InferTable"
  | .types => .named "blood.Types"
  | .index => .named "TypeInterner"
  | .origin => .named "ExpectOrigin"
  | .site => .named "blood.Site"
  | .kind => .named "InferKind"
  | .var => .named "blood.UVarId"
  | .ty => .named "blood.TyId"
  | .node => .named "blood.TyNode"
  | .slot => .named "InferState"
  | .error => .named "blood.Unsupported"
  | .outcome => .unit
  | .pair => .pair (.named "blood.UVarId") (.named "blood.TyId")

/-- Physical representation of the interner remains polymorphic. -/
abbrev Value (ι : Type) : Kind → Type
  | .bool => Bool
  | .size => Nat
  | .rank => UInt8
  | .state => State
  | .types => List Ty
  | .index => ι
  | .origin => Origin
  | .site => Nat
  | .kind => Constraint
  | .var => Var
  | .ty => TypeId
  | .node => Ty
  | .slot => Slot
  | .error => Unsupported
  | .outcome => Except Unsupported TypeId
  | .pair => Var × TypeId

/-- Locals are accessible by name and type. -/
abbrev Scope := List (String × Kind)

/-- Only the explicitly typed byte appears as a constant. -/
inductive Literal : Kind → Type where
  /-- New rank. -/
  | zero : Literal .rank

/-- Each method lookup has its own ordinal direction. -/
inductive Unary : Kind → Kind → Type where
  /-- Physical length of the slots vector. -/
  | slots : Unary .state .size
  /-- Narrow to a UVarId only within its representation. -/
  | ofSize : Unary .size .var
  /-- Widen a variable to index either immutable column. -/
  | index : Unary .var .size
  /-- Call the location method. -/
  | site : Unary .origin .site

/-- Lookup expressions and the returned tuple. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Canonical type. -/
  | ty : Binary .state .size .ty
  /-- Original provenance. -/
  | origin : Binary .state .size .origin
  /-- Pair construction preserves the two ordinal domains. -/
  | pair : Binary .var .ty .pair

/-- Field order for the two record literals. -/
inductive Make : Scope → Kind → Type where
  /-- The interning request. -/
  | infer : Make [("var", .var)] .node
  /-- A new singleton. -/
  | unbound : Make [("site", .site), ("origin", .origin), ("kind", .kind)] .slot

/-- Vocabulary for the three functions on InferTable. -/
abbrev language : Language where
  Kind := Kind
  spell := spell
  truth := .bool
  size := .size
  Const := Literal
  Unary := Unary
  Binary := Binary
  Call := Make
  name := fun | .infer => "Infer" | .unbound => "Unbound"
  recordHead := fun
    | .infer => some (.field (.field (.var "blood") "TyNode") "Infer")
    | .unbound => some (.field (.var "InferState") "Unbound")
  Pattern := fun _ _ => Empty
  constant := fun | .zero => .number "0u8"
  unary := fun
    | .slots, x => .call (.field (.field x "slots") "len") .nil
    | .ofSize, x => .call (.field (.field (.var "blood") "Ordinal") "of") (.cons x .nil)
    | .index, x => .call (.field (.field (.var "blood") "Ordinal") "index") (.cons x .nil)
    | .site, x => .call (.field (.var "ExpectOrigin") "site") (.cons x .nil)
  binary := fun
    | .ty, x, i => .index (.field x "tys") i
    | .origin, x, i => .index (.field x "origins") i
    | .pair, v, t => .pair v t
  pattern := Empty.elim

/-- An expression in the allocation vocabulary. -/
abbrev Term := Prove.Source.Typed.Term language

/-- Lexical resolution rules out shadowing and type mismatches. -/
def read {Γ : Scope} {k : Kind} (n : String)
    (ok : (resolve n k Γ).isSome = true := by rfl) : Term Γ k :=
  .var ((resolve n k Γ).get ok)

/-- The slot stores the explicit site and the opaque reason. The
location method proves the site matches the origin's redundant copy. -/
def make {ι : Type} {Γ : Scope} {k : Kind} :
    Make Γ k → Environment (Value ι) Γ → Option (Value ι k)
  | .infer, (v, ()) => some (.infer v.index)
  | .unbound, (atSite, o, k, ()) => some (.unbound ⟨atSite, o.reason⟩ k)

/-- Precondition of ordinal_word for a UVarId. -/
def ordinal (n : Nat) : Option Var :=
  if n < 2^32 then some ⟨n⟩ else none

/-- The source site method is linked separately. All ordinal operations
and vector reads check physical representability. -/
abbrev meaning (ι : Type) (site : Origin → Option Nat) : Meaning language where
  Value := Value ι
  test := id
  boolean := id
  bound := id
  index := id
  constant := fun | .zero => 0
  unary := fun
    | .slots, s => some s.arena.table.rows.slots.length
    | .ofSize, n => ordinal n
    | .index, v => if v.index < 2^32 then some v.index else none
    | .site, o => site o
  binary := fun
    | .ty, s, i => s.arena.tys[i]?
    | .origin, s, i => s.arena.origins[i]?
    | .pair, v, t => some (v, t)
  invoke := make
  select := Empty.elim
  collect := Empty.elim
  elements := Empty.elim

end Blood.Compiler.Infer.Fresh.Source
