import Blood.Compiler.Own.Raw.Links
import Blood.Prove.Source.Typed.Block

namespace Blood.Compiler.Own.Raw.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Overlap (Key)
open Intern (Base base)
open Surface (Expr)

/-- Types in the six declarations before Euler numbering. -/
inductive Kind where
  /-- Immutable tree parameter. -/
  | tree
  /-- Exclusive tree parameter. -/
  | mutTree
  /-- Distinct local ordinal. -/
  | localId
  /-- Distinct temporary ordinal. -/
  | tempId
  /-- u64 index or size. -/
  | size
  /-- u32 root slot or time. -/
  | word
  /-- CFG root. -/
  | root
  /-- OwnPathId. -/
  | pathId
  /-- Optional id. -/
  | optional
  /-- A path projection. -/
  | step
  /-- A lookup key in the edge map. -/
  | edge
  /-- A path table entry. -/
  | row
  /-- A bit or comparison. -/
  | bool
  /-- A slice of projections. -/
  | slice
  /-- Stored path steps. -/
  | steps
  /-- The path vector. -/
  | paths
  /-- The local and temporary slot vectors. -/
  | slots
  /-- A vector of path ids. -/
  | ids
  /-- Parent-to-child map. -/
  | edges
deriving DecidableEq

/-- The exact parameter and local declaration syntax. -/
def spell : Kind → Surface.Ty
  | .tree => .named "OwnPathTree"
  | .mutTree => .mutable (.named "OwnPathTree")
  | .localId => .named "blood.LocalId"
  | .tempId => .named "blood.cfg.TempId"
  | .size => .named "u64"
  | .word => .named "u32"
  | .root => .named "blood.cfg.Root"
  | .pathId => .named "OwnPathId"
  | .optional => .app "Option" (.named "OwnPathId")
  | .step => .named "blood.PathStep"
  | .edge => .named "OwnStepKey"
  | .row => .named "OwnPath"
  | .bool => .named "bool"
  | .slice => .slice (.named "blood.PathStep")
  | .steps => .app "Vec" (.named "blood.PathStep")
  | .paths => .app "Vec" (.named "OwnPath")
  | .slots => .app "Vec" (.named "u32")
  | .ids => .app "Vec" (.named "OwnPathId")
  | .edges => .app2 "Map" (.named "OwnStepKey") (.named "OwnPathId")

/-- Denotations of the graph, its fields and operands. -/
abbrev Value : Kind → Type
  | .tree | .mutTree => State
  | .localId | .tempId | .size => Nat
  | .word => UInt32
  | .root => Root
  | .pathId => Id
  | .optional => Option Id
  | .step => Key
  | .edge => StepKey
  | .row => Path
  | .bool => Bool
  | .slice | .steps => List Key
  | .paths => List Path
  | .slots => List UInt32
  | .ids => List Id
  | .edges => Edges

/-- Constants, retaining separate surface spellings for the two ones. -/
inductive Const : Kind → Type where
  /-- std.u32.MAX -/
  | missing : Const .word
  /-- A 32-bit time literal. -/
  | zero : Const .word
  /-- Unsuffixed capacity increment. -/
  | one : Const .size
  /-- Explicit u64 increment. -/
  | one64 : Const .size
  /-- Negative initial flags. -/
  | no : Const .bool
  /-- Empty projection vector. -/
  | steps : Const .steps
  /-- Empty list of child ids. -/
  | ids : Const .ids
  /-- Option.None -/
  | none : Const .optional
  /-- Option<OwnPathId>.None -/
  | absent : Const .optional

/-- Qualified access, conversions and constructors. -/
inductive Unary : Kind → Kind → Type where
  /-- A local ordinal. -/
  | localIndex : Unary .localId .size
  /-- A temporary ordinal. -/
  | tempIndex : Unary .tempId .size
  /-- A path ordinal. -/
  | index : Unary .pathId .size
  /-- Look up local roots. -/
  | locals : Unary .tree .slots
  /-- Look up temporary roots. -/
  | temps : Unary .tree .slots
  /-- Look up the arena. -/
  | arena : Unary .tree .word
  /-- Number of slots in a sparse column. -/
  | slotLen : Unary .slots .size
  /-- Widen a raw id. -/
  | wide : Unary .word .size
  /-- Narrow the path count. -/
  | narrow : Unary .size .word
  /-- Form a new path ordinal. -/
  | ordinal : Unary .size .pathId
  /-- Option.Some -/
  | someId : Unary .pathId .optional
  /-- Option<OwnPathId>.Some -/
  | parent : Unary .pathId .optional
  /-- Read the paths column via an exclusive tree. -/
  | paths : Unary .mutTree .paths
  /-- Read the child map. -/
  | edges : Unary .mutTree .edges
  /-- Number of allocated paths. -/
  | count : Unary .paths .size
  /-- Read the vector of steps in a path. -/
  | steps : Unary .row .steps
  /-- Number of projections in a parent. -/
  | length : Unary .steps .size
  /-- Allocate an empty vector, reserving room. -/
  | reserve : Unary .size .steps
  /-- Parent's root. -/
  | root : Unary .row .root
  /-- Cached index bit. -/
  | element : Unary .row .bool
  /-- Cached dereference bit. -/
  | deref : Unary .row .bool
  /-- Linear ancestor bit. -/
  | linear : Unary .row .bool
  /-- Linear enum ancestor bit. -/
  | linearEnum : Unary .row .bool

/-- Strict two-argument operations. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Test for missing. -/
  | equal : Binary .word .word .bool
  /-- Bounds check. -/
  | lt : Binary .size .size .bool
  /-- Compute capacity. -/
  | add : Binary .size .size .size
  /-- Indexed read of a slot. -/
  | get : Binary .slots .size .word
  /-- Read a path. -/
  | path : Binary .paths .size .row
  /-- Call own_path_root_opt. -/
  | lookup : Binary .mutTree .root .optional
  /-- Map lookup. -/
  | cloned : Binary .edges .edge .optional
  /-- OwnStepKey record literal. -/
  | pair : Binary .pathId .step .edge

/-- Branches refine the local context. -/
inductive Pattern : Kind → List (String × Kind) → Type where
  /-- A Local with its local ordinal. -/
  | local : Pattern .root [("local", .localId)]
  /-- A Temp with its temp ordinal. -/
  | temp : Pattern .root [("temp", .tempId)]
  /-- Arena ignores the block. -/
  | arena : Pattern .root []
  /-- Projection through an index. -/
  | element : Pattern .step []
  /-- Dereference. -/
  | deref : Pattern .step []
  /-- A successful index lookup. -/
  | hit : Pattern .optional [("value", .pathId)]

end Blood.Compiler.Own.Raw.Source
