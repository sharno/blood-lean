import Blood.Compiler.Own.Table
import Blood.Prove.Source.Typed.Command

namespace Blood.Compiler.Own.Euler
open Prove.Source (Ref resolve Environment)
open Prove.Source.Typed (Language Meaning Mutable Effects Flow Result Cmd)
open Surface (Expr)

/-- The immutable table, root list and mutable time columns of the
source parameter. Its length does not change in this procedure. -/
structure Tree where
  /-- Address keys and child lists. -/
  cells : Table
  /-- Enumeration order of top-level nodes. -/
  roots : List Id
  /-- Current contents of the indexed time columns. -/
  marks : Id → Stamp

/-- Types needed by own_path_finish_euler. -/
inductive Kind where
  /-- The only parameter is exclusive. -/
  | tree
  /-- An OwnPathId. -/
  | pathId
  /-- A u64 cursor or index. -/
  | size
  /-- The u32 clock. -/
  | clock
  /-- Guard. -/
  | bool
  /-- Nested vectors as well as both kinds of stack. -/
  | vec (item : Kind)
deriving DecidableEq

/-- The exact surface spelling of each type. -/
def spell : Kind → Surface.Ty
  | .tree => .mutable (.named "OwnPathTree")
  | .pathId => .named "OwnPathId"
  | .size => .named "u64"
  | .clock => .named "u32"
  | .bool => .named "bool"
  | .vec item => .app "Vec" (spell item)

/-- Mathematical integers for unsigned values, with checks at the
arithmetic operations. Vector order agrees with source index order. -/
abbrev Value : Kind → Type
  | .tree => Tree
  | .pathId => Id
  | .size | .clock => Nat
  | .bool => Bool
  | .vec k => List (Value k)

/-- Only the literals used in the procedure. -/
inductive Const : Kind → Type where
  /-- Empty vector at its declared type. -/
  | empty {k} : Const (.vec k)
  /-- Index zero. -/
  | zero : Const .size
  /-- Cursor increment and top offset. -/
  | one : Const .size
  /-- Initial clock and time increment. -/
  | initial : Const .clock

/-- Reads of the tree and of locals. -/
inductive Unary : Kind → Kind → Type where
  /-- Dense ordinal number. -/
  | ordinal : Unary .pathId .size
  /-- All roots at procedure entry. -/
  | roots : Unary .tree (.vec .pathId)
  /-- All child lists in physical order. -/
  | children : Unary .tree (.vec (.vec .pathId))
  /-- Length of a vector. -/
  | len {k} : Unary (.vec k) .size

/-- All operations on two operands. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Partial vector lookup. -/
  | get {k} : Binary (.vec k) .size k
  /-- Test whether the stack is nonempty. -/
  | gt : Binary .size .size .bool
  /-- Compare the cursor to the number of children. -/
  | lt : Binary .size .size .bool
  /-- Compute top. -/
  | sub : Binary .size .size .size
  /-- Advance a cursor. -/
  | add : Binary .size .size .size
  /-- Advance the u32 clock. -/
  | tick : Binary .clock .clock .clock

/-- The only nonlocal writes admitted by the procedure. -/
inductive Target : Kind → Kind → Type where
  /-- In-place cursor stack update. -/
  | cursor : Target (.vec .size) .size
  /-- tree.paths[i].tin -/
  | enter : Target .tree .clock
  /-- tree.paths[i].tout -/
  | leave : Target .tree .clock

/-- Preserve the surface representation of each unary expression. -/
def Unary.erase {a b : Kind} : Unary a b → Expr → Expr
  | .ordinal, x => .call (.field (.field (.var "blood") "Ordinal") "index") (.cons x .nil)
  | .roots, x => .field x "top_roots"
  | .children, x => .field x "child_lists"
  | .len, x => .call (.field x "len") .nil

/-- Exact indexing and operator spellings. -/
def Binary.erase {a b c : Kind} : Binary a b c → Expr → Expr → Expr
  | .get, x, y => .index x y
  | .gt, x, y => .binary .gt x y
  | .lt, x, y => .binary .lt x y
  | .sub, x, y => .binary .sub x y
  | .add, x, y | .tick, x, y => .binary .add x y

/-- Typed, read-only vocabulary of expressions. -/
abbrev language : Language where
  Kind := Kind
  Call := fun _ _ => Empty
  name := Empty.elim
  spell := spell
  truth := .bool
  size := .size
  Const := Const
  Unary := Unary
  Binary := Binary
  Pattern := fun _ _ => Empty
  constant := fun
    | .empty => .vector .nil
    | .zero => .number "0"
    | .one | .initial => .number "1"
  unary := Unary.erase
  binary := Binary.erase
  pattern := Empty.elim

/-- Indexed writes distinguish the two fields and the cursor vector. -/
abbrev effects : Effects language where
  vec := Kind.vec
  Target := Target
  target := fun
    | .cursor, x, i => .index x i
    | .enter, x, i => .field (.index (.field x "paths") i) "tin"
    | .leave, x, i => .field (.index (.field x "paths") i) "tout"

end Blood.Compiler.Own.Euler
