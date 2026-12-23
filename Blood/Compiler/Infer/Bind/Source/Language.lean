import Blood.Compiler.Infer.Bind.Model
import Blood.Prove.Source.Typed.Control.Fallible

namespace Blood.Compiler.Infer.Solver
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning prepend)
open Prove.Source.Typed.Control (Actions Runtime Output Stmt Fallible Transfer dropBindings)
open Occurs (State)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-- The solver operates on the combined state, retaining scratch
across both successful and failed unification attempts. -/
inductive Kind where
  /-- Branch input. -/
  | bool
  /-- Physical vector index. -/
  | size
  /-- Union rank. -/
  | rank
  /-- Inference variable. -/
  | var
  /-- Interned type. -/
  | ty
  /-- Physical type row. -/
  | node
  /-- Body type table. -/
  | types
  /-- Slot before or after a bind. -/
  | slot
  /-- Mutable inference table. -/
  | state
  /-- Error payload. -/
  | error
  /-- Unit call carrying a possible typed failure. -/
  | outcome
  /-- Dense column. -/
  | vec (item : Kind)
deriving DecidableEq

/-- Type spellings used on the parameter and local annotations. -/
def spell : Kind → Surface.Ty
  | .bool => .named "bool"
  | .size => .named "u64"
  | .rank => .named "u8"
  | .var => .named "blood.UVarId"
  | .ty => .named "blood.TyId"
  | .node => .named "blood.TyNode"
  | .types => .named "blood.Types"
  | .slot => .named "InferState"
  | .state => .named "InferTable"
  | .error => .named "UnifyErr"
  | .outcome => .unit
  | .vec k => .app "Vec" (spell k)

/-- Runtime values. A failure is distinct from a failed interpretation. -/
abbrev Value : Kind → Type
  | .bool => Bool
  | .size => Nat
  | .rank => UInt8
  | .var => Var
  | .ty => TypeId
  | .node => Ty
  | .types => List Ty
  | .slot => Slot
  | .state => State
  | .error => UnifyErr
  | .outcome => Except UnifyErr Unit
  | .vec k => List (Value k)

/-- Local scopes and record layouts. -/
abbrev Scope := List (String × Kind)

/-- Source literals. -/
inductive Const : Kind → Type where
  /-- Untyped ordinal zero. -/
  | zero : Const .size

/-- Variable and type coordinates are kept distinct until indexing. -/
inductive Unary : Kind → Kind → Type where
  /-- Convert a variable to an offset. -/
  | varIndex : Unary .var .size
  /-- Convert a type ordinal to an offset. -/
  | tyIndex : Unary .ty .size
  /-- The fallback diagnostic ID. -/
  | ofIndex : Unary .size .ty
  /-- Interned nodes. -/
  | nodes : Unary .types (.vec .node)
  /-- Canonical names. -/
  | tys : Unary .state (.vec .ty)
  /-- Variable bindings. -/
  | slots : Unary .state (.vec .slot)
  /-- Physical rank vector. -/
  | ranks : Unary .state (.vec .rank)
  /-- Column length. -/
  | len {k} : Unary (.vec k) .size

/-- Bounds tests and indexing. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Branch for an in-range value. -/
  | lt : Binary .size .size .bool
  /-- Branch for an absent value. -/
  | ge : Binary .size .size .bool
  /-- Partial vector read. -/
  | get {k} : Binary (.vec k) .size k

/-- Type node patterns bind only the field specified by the tag. -/
inductive Pattern : Kind → Scope → Type where
  /-- Variable with its actual local binding name. -/
  | variable (name : String) : Pattern .node [(name, .var)]

/-- The actual field order appears in the types of these constructors. -/
inductive Make : Scope → Kind → Type where
  /-- One proposed assignment. -/
  | bound : Make [("ty", .ty)] .slot
  /-- Rejected type IDs. -/
  | mismatch : Make [("left", .ty), ("right", .ty)] .error
  /-- The offending class and concrete target. -/
  | cycle : Make [("var", .var), ("ty", .ty)] .error

/-- Name the primitive and every field in its original order. -/
abbrev language : Language where
  Kind := Kind
  spell := spell
  truth := .bool
  size := .size
  Const := Const
  Unary := Unary
  Binary := Binary
  Call := Make
  name := fun
    | .bound => "Bound"
    | .mismatch => "Mismatch"
    | .cycle => "Cycle"
  recordHead := fun
    | .bound => some (.field (.var "InferState") "Bound")
    | .mismatch => some (.field (.var "UnifyErr") "Mismatch")
    | .cycle => some (.field (.var "UnifyErr") "Cycle")
  Pattern := Pattern
  pattern := fun
    | .variable name => .record (.field (.field (.var "blood") "TyNode") "Infer")
        (.cons "var" (.var name) .nil)
  constant := fun | .zero => .number "0"
  unary := fun
    | .varIndex, x | .tyIndex, x => .call (.field (.field (.var "blood") "Ordinal") "index") (.cons x .nil)
    | .ofIndex, x => .call (.field (.field (.var "blood") "Ordinal") "of") (.cons x .nil)
    | .nodes, x => .field x "nodes"
    | .tys, x => .field x "tys"
    | .slots, x => .field x "slots"
    | .ranks, x => .field x "ranks"
    | .len, x => .call (.field x "len") .nil
  binary := fun
    | .lt, x, y => .binary .lt x y
    | .ge, x, y => .binary .ge x y
    | .get, x, y => .index x y

/-- Typed expression with a checked lexical index. -/
abbrev Term := Prove.Source.Typed.Term language

/-- Read a local by name. -/
def read {Γ : Scope} {k : Kind} (n : String)
    (ok : (resolve n k Γ).isSome = true := by rfl) : Term Γ k :=
  .var ((resolve n k Γ).get ok)

/-- Only the mutable parameter may supply an inference procedure receiver. -/
abbrev Dest (Γ : Scope) := Ref "inf" Kind.state Γ

/-- Locate the parameter before entering the interpreter. -/
def dest {Γ : Scope} (ok : (resolve "inf" Kind.state Γ).isSome = true := by rfl) : Dest Γ :=
  (resolve "inf" Kind.state Γ).get ok

end Blood.Compiler.Infer.Solver
