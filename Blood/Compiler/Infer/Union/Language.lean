import Blood.Compiler.Infer.Union.Model
import Blood.Prove.Source.Typed.Control.Fallible

namespace Blood.Compiler.Infer.Rule
open Blood.Surface (Expr)
open Prove.Source.Typed (Language)

/-- Operand sorts for the inference rules. -/
inductive Kind where
  /-- Branch condition. -/
  | bool
  /-- Vector offsets. -/
  | size
  /-- Rank byte. -/
  | rank
  /-- Inference variable id. -/
  | var
  /-- Interned type id. -/
  | ty
  /-- Original diagnostic site. -/
  | site
  /-- Original expectation, distinct from the site. -/
  | origin
  /-- Signed high half of a literal. -/
  | signed
  /-- Low half or floating-point bits. -/
  | bits
  /-- Constraint kind. -/
  | kind
  /-- Subject of the join match. -/
  | pair
  /-- Inference state. -/
  | slot
  /-- A journal entry. -/
  | undo
  /-- Projection of the current inference environment. -/
  | arena
  /-- A typed inference failure. -/
  | error
  /-- An optional result remains distinct from an invalid evaluation. -/
  | opt (item : Kind)
  /-- One physical column. -/
  | vec (item : Kind)
deriving DecidableEq

/-- Type names as declared by the compiler. -/
def spell : Kind → Surface.Ty
  | .bool => .named "bool"
  | .size | .bits => .named "u64"
  | .rank => .named "u8"
  | .var => .named "blood.UVarId"
  | .ty => .named "blood.TyId"
  | .site => .named "blood.Site"
  | .origin => .named "ExpectOrigin"
  | .signed => .named "i64"
  | .kind => .named "InferKind"
  | .pair => .pair (.named "InferKind") (.named "InferKind")
  | .slot => .named "InferState"
  | .undo => .named "InferUndo"
  | .arena => .named "InferTable"
  | .error => .named "UnifyErr"
  | .opt k => .app "Option" (spell k)
  | .vec k => .app "Vec" (spell k)

/-- The opaque site and provenance projections are recombined on writes. -/
abbrev Value : Kind → Type
  | .bool => Bool
  | .size | .site | .origin => Nat
  | .signed => Int64
  | .bits => UInt64
  | .rank => UInt8
  | .var => Var
  | .ty => TypeId
  | .kind => Constraint
  | .pair => Constraint × Constraint
  | .slot => Slot
  | .undo => Undo
  | .arena => Arena
  | .error => UnifyErr
  | .opt k => Option (Value k)
  | .vec k => List (Value k)

/-- List of bound variables, innermost first. -/
abbrev Scope := List (String × Kind)

/-- Literal operands. -/
inductive Const : Kind → Type where
  /-- Unsuffixed zero. -/
  | zero : Const .size
  /-- Unsuffixed one inferred as a byte. -/
  | one : Const .rank
  /-- Empty option of known payload type. -/
  | absent {k} : Const (.opt k)

/-- Primitive projections and constructors. -/
inductive Unary : Kind → Kind → Type where
  /-- ID into a physical offset. -/
  | index : Unary .var .size
  /-- Diagnostic fallback ordinal. -/
  | ofIndex : Unary .size .ty
  /-- Variable state column. -/
  | slots : Unary .arena (.vec .slot)
  /-- Union rank column. -/
  | ranks : Unary .arena (.vec .rank)
  /-- Original names. -/
  | tys : Unary .arena (.vec .ty)
  /-- Open checkpoints. -/
  | marks : Unary .arena (.vec .size)
  /-- Vector length. -/
  | len {k} : Unary (.vec k) .size
  /-- Option constructor. -/
  | present {k} : Unary k (.opt k)
  /-- A parent pointer. -/
  | link : Unary .var .slot

/-- Binary operands, including the shared literal match subject. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Index a column. -/
  | get {k} : Binary (.vec k) .size k
  /-- Rank order. -/
  | lower : Binary .rank .rank .bool
  /-- Tied rank. -/
  | tie : Binary .rank .rank .bool
  /-- Identical variables. -/
  | same : Binary .var .var .bool
  /-- Identical constraints including payload. -/
  | equal : Binary .kind .kind .bool
  /-- Nonempty mark vector. -/
  | ne : Binary .size .size .bool
  /-- Valid index. -/
  | lt : Binary .size .size .bool
  /-- Missing row. -/
  | ge : Binary .size .size .bool
  /-- Tuple constructor. -/
  | pair : Binary .kind .kind .pair

/-- Arguments of infer_join_kind. -/
abbrev joinArgs : Scope := [("parent", .kind), ("child", .kind)]

/-- A record head specifies its named fields and their types. -/
inductive Call : Scope → Kind → Type where
  /-- Combine two representative labels. -/
  | join : Call joinArgs (.opt .kind)
  /-- Integer literal record. -/
  | int : Call [("high", .signed), ("low", .bits)] .kind
  /-- Floating literal record. -/
  | float : Call [("bits", .bits)] .kind
  /-- Save both components. -/
  | undo : Call [("index", .size), ("slot", .slot), ("rank", .rank)] .undo
  /-- Reconstruct the surviving unbound state. -/
  | unbound : Call [("site", .site), ("origin", .origin), ("kind", .kind)] .slot
  /-- Preserve error argument order. -/
  | mismatch : Call [("left", .ty), ("right", .ty)] .error

/-- The complete ordered set of patterns read by these functions. -/
inductive Pattern : Kind → Scope → Type where
  /-- A general parent. -/
  | left : Pattern .pair [("k", .kind)]
  /-- A general child. -/
  | right : Pattern .pair [("k", .kind)]
  /-- Two integral labels. -/
  | ints : Pattern .pair [("high", .signed), ("low", .bits)]
  /-- Two floating labels. -/
  | floats : Pattern .pair [("bits", .bits)]
  /-- One of each numeric family, in either order. -/
  | mixed : Pattern .pair []
  /-- All fields of the parent. -/
  | parent : Pattern .slot [("site", .site), ("origin", .origin), ("pk", .kind)]
  /-- The child kind alone. -/
  | child : Pattern .slot [("ck", .kind)]
  /-- A link or a concrete binding. -/
  | other : Pattern .slot []
  /-- Test for a pending slot replacement. -/
  | hasSlot : Pattern (.opt .slot) []
  /-- Extract the pending slot. -/
  | slot : Pattern (.opt .slot) [("slot", .slot)]

end Blood.Compiler.Infer.Rule
