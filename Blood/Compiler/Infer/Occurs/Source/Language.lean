import Blood.Compiler.Infer.Occurs.Machine
import Blood.Prove.Source.Typed.Control.Eval

namespace Blood.Compiler.Infer.Occurs.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning)

/-- Sorts at the occurs-check boundary. -/
inductive Kind where
  /-- Truth value. -/
  | bool
  /-- Index into a dense vector. -/
  | size
  /-- Wrapping generation. -/
  | stamp
  /-- Inference variable. -/
  | var
  /-- Type ID. -/
  | ty
  /-- One child or the end of its enumeration. -/
  | child
  /-- Type node. -/
  | node
  /-- Type table. -/
  | types
  /-- Inference table and scratch. -/
  | state
  /-- Dense vector. -/
  | vec (item : Kind)
deriving DecidableEq

/-- Exact source type names. -/
def spell : Kind → Surface.Ty
  | .bool => .named "bool"
  | .size => .named "u64"
  | .stamp => .named "u32"
  | .var => .named "blood.UVarId"
  | .ty => .named "blood.TyId"
  | .child => .app "Option" (.named "blood.TyId")
  | .node => .named "blood.TyNode"
  | .types => .named "blood.Types"
  | .state => .named "InferTable"
  | .vec k => .app "Vec" (spell k)

/-- Model values, with distinct stamp, variable and type coordinates. -/
abbrev Value : Kind → Type
  | .bool => Bool
  | .size => Nat
  | .stamp => UInt32
  | .var => Var
  | .ty => TypeId
  | .child => Option TypeId
  | .node => Ty
  | .types => List Ty
  | .state => State
  | .vec k => List (Value k)

/-- Local names and their types. -/
abbrev Scope := List (String × Kind)

/-- Constants and their suffixes. -/
inductive Const : Kind → Type where
  /-- No occurrence. -/
  | no : Const .bool
  /-- Occurrence. -/
  | yes : Const .bool
  /-- Index zero. -/
  | zero : Const .size
  /-- Unit increment. -/
  | one : Const .size
  /-- Cleared stamp. -/
  | clear : Const .stamp
  /-- Starting generation after a rollover. -/
  | start : Const .stamp

/-- Projection operations. -/
inductive Unary : Kind → Kind → Type where
  /-- Interned ordinal. -/
  | index : Unary .ty .size
  /-- Type body. -/
  | nodes : Unary .types (.vec .node)
  /-- Vector length. -/
  | length {k} : Unary (.vec k) .size
  /-- Last allocated stamp. -/
  | gen : Unary .state .stamp
  /-- Stamp table. -/
  | seen : Unary .state (.vec .stamp)
  /-- Pending and completed entries. -/
  | work : Unary .state (.vec .ty)

/-- Primitive operations with two arguments. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- A checked vector read. -/
  | get {k} : Binary (.vec k) .size k
  /-- Equality at the queue end. -/
  | eq : Binary .size .size .bool
  /-- In-range type. -/
  | lt : Binary .size .size .bool
  /-- Out-of-range type. -/
  | ge : Binary .size .size .bool
  /-- Advance the index. -/
  | add : Binary .size .size .size
  /-- Generation wraps. -/
  | wrap : Binary .stamp .stamp .stamp
  /-- Generation is zero. -/
  | same : Binary .stamp .stamp .bool
  /-- Unseen row. -/
  | ne : Binary .stamp .stamp .bool
  /-- Read one child from the shared type API. -/
  | child : Binary .node .size .child

/-- Data supplied by each successful test. -/
inductive Pattern : Kind → Scope → Type where
  /-- The first node uses a different binding from the inner loop. -/
  | variable (name : String) : Pattern .node [(name, .var)]
  /-- The childless fast path. -/
  | absent : Pattern .child []
  /-- Each child as it is enumerated. -/
  | present : Pattern .child [("child", .ty)]

/-- Rendering is independent of the imported helper implementations. -/
abbrev language : Language where
  Kind := Kind
  spell := spell
  truth := .bool
  size := .size
  Const := Const
  Unary := Unary
  Binary := Binary
  Call := fun _ _ => Empty
  name := Empty.elim
  Pattern := Pattern
  pattern := fun
    | .variable name => .record (.field (.field (.var "blood") "TyNode") "Infer")
        (.cons "var" (.var name) .nil)
    | .absent => .implicitTag "None"
    | .present => .call (.implicitTag "Some") (.cons (.var "child") .nil)
  constant := fun
    | .no => .var "false"
    | .yes => .var "true"
    | .zero => .number "0"
    | .one => .number "1"
    | .clear => .number "0u32"
    | .start => .number "1u32"
  unary := fun
    | .index, x => .call (.field (.field (.var "blood") "Ordinal") "index") (.cons x .nil)
    | .nodes, x => .field x "nodes"
    | .length, x => .call (.field x "len") .nil
    | .gen, x => .field x "seen_gen"
    | .seen, x => .field x "seen"
    | .work, x => .field x "occurs_work"
  binary := fun
    | .get, x, y => .index x y
    | .eq, x, y | .same, x, y => .binary .eq x y
    | .lt, x, y => .binary .lt x y
    | .ge, x, y => .binary .ge x y
    | .add, x, y => .binary .add x y
    | .wrap, x, y => .call (.field x "wrapping_add") (.cons y .nil)
    | .ne, x, y => .binary .ne x y
    | .child, x, y => .call (.field (.var "blood") "ty_child_at") (.cons x (.cons y .nil))

/-- An expression in this fragment. -/
abbrev Term := Prove.Source.Typed.Term language

/-- Read through a statically resolved local. -/
def read {Γ : Scope} {k : Kind} (n : String)
    (ok : (resolve n k Γ).isSome = true := by rfl) : Term Γ k :=
  .var ((resolve n k Γ).get ok)

/-- Local writes must have the right destination type. -/
def ref {Γ : Scope} {k : Kind} (n : String)
    (ok : (resolve n k Γ).isSome = true := by rfl) : Ref n k Γ :=
  (resolve n k Γ).get ok

end Blood.Compiler.Infer.Occurs.Source
