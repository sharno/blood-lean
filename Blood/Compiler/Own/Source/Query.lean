import Blood.Compiler.Own.Table
import Blood.Prove.Source.Typed.Block

namespace Blood.Compiler.Own.Source
open Blood.Prove.Source (Environment Ref resolve)
open Blood.Prove.Source.Typed (Language Meaning)
open Blood.Surface (Expr Ty)
open Overlap (Key aliases)

/-- Types reachable in the two read-only queries. -/
inductive Kind where
  /-- OwnPathTree, restricted to the column read here. -/
  | tree
  /-- The paths vector. -/
  | rows
  /-- One path entry. -/
  | row
  /-- A path ordinal. -/
  | pathId
  /-- Machine index. -/
  | size
  /-- Interval endpoint. -/
  | time
  /-- Storage root. -/
  | root
  /-- Index-free projections. -/
  | steps
  /-- Query answer. -/
  | bool
deriving DecidableEq

/-- Surface types, retaining the vector type. -/
def spell : Kind → Surface.Ty
  | .tree => .named "OwnPathTree"
  | .rows => .app "Vec" (.named "OwnPath")
  | .row => .named "OwnPath"
  | .pathId => .named "OwnPathId"
  | .size => .named "u64"
  | .time => .named "u32"
  | .root => .named "blood.cfg.Root"
  | .steps => .app "Vec" (.named "blood.PathStep")
  | .bool => .named "bool"

/-- The queries never change the tree. They cannot read any fields
outside this projection. Clock values have already been range checked. -/
abbrev Value : Kind → Type
  | .tree | .rows => List Row
  | .row => Row
  | .pathId => Id
  | .size | .time => Nat
  | .root => Root
  | .steps => List Key
  | .bool => Bool

/-- The only constants are Boolean. -/
inductive Const : Kind → Type where
  /-- A Boolean literal. -/
  | truth (b : Bool) : Const .bool

/-- Field accesses and the ordinal conversion. -/
inductive Unary : Kind → Kind → Type where
  /-- Extract the dense ordinal. -/
  | index : Unary .pathId .size
  /-- Read the path vector. -/
  | paths : Unary .tree .rows
  /-- Opening time. -/
  | tin : Unary .row .time
  /-- Closing time. -/
  | tout : Unary .row .time
  /-- CFG base. -/
  | root : Unary .row .root
  /-- Path from the base. -/
  | steps : Unary .row .steps

/-- Comparisons, a fallible read, and the imported classifier. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Index one entry in the path vector. -/
  | get : Binary .rows .size .row
  /-- Non-strict time comparison. -/
  | le : Binary .time .time .bool
  /-- Distinct storage objects. -/
  | ne : Binary .root .root .bool
  /-- Call the shared steps_alias routine. -/
  | alias : Binary .steps .steps .bool

/-- Erase the primitive with its operand. -/
def Unary.erase {a b : Kind} : Unary a b → Expr → Expr
  | .index, x => .call (.field (.field (.var "blood") "Ordinal") "index") (.cons x .nil)
  | .paths, x => .field x "paths"
  | .tin, x => .field x "tin"
  | .tout, x => .field x "tout"
  | .root, x => .field x "root"
  | .steps, x => .field x "steps"

/-- Recover every use of both operands, including the qualified call. -/
def Binary.erase {a b c : Kind} : Binary a b c → Expr → Expr → Expr
  | .get, x, y => .index x y
  | .le, x, y => .binary .le x y
  | .ne, x, y => .binary .ne x y
  | .alias, x, y =>
    .call (.field (.field (.var "blood") "place") "steps_alias") (.cons x (.cons y .nil))

/-- No pattern operation is assumed. -/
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
  constant := fun | .truth true => .var "true" | .truth false => .var "false"
  unary := Unary.erase
  binary := Binary.erase
  pattern := Empty.elim

/-- The imported call can fail at this level. -/
abbrev Alias := List Key → List Key → Option Bool

/-- Interpret every read, including repeated reads and left-to-right
short circuiting, using the shared interpreter. -/
abbrev meaning (check : Alias) : Meaning language where
  Value := Value
  invoke := Empty.elim
  test := id
  boolean := id
  index := id
  bound := id
  constant := fun | .truth b => b
  unary := fun
    | .index, i => some i.index
    | .paths, d => some d
    | .tin, r => some r.stamp.enter
    | .tout, r => some r.stamp.leave
    | .root, r => some r.addr.root
    | .steps, r => some r.addr.steps
  binary := fun
    | .get, d, i => d[i]?
    | .le, a, b => some (decide (a ≤ b))
    | .ne, a, b => some (decide (a ≠ b))
    | .alias, a, b => check a b
  collect := Empty.elim
  elements := Empty.elim
  select := Empty.elim

end Blood.Compiler.Own.Source
