import Blood.Compiler.Types.Program.Patterns

namespace Blood.Compiler.Types.Program
open Surface (Expr)

/-- Compare two parameter lists. -/
abbrev binderArgs : Scope := [("ps", .params), ("qs", .params)]

/-- Inspect the child at an index. -/
abbrev childArgs : Scope := [("n", .node), ("i", .size)]

/-- A single node argument. -/
abbrev nodeArgs : Scope := [("n", .node)]

/-- The fields of a single-child comparison. -/
abbrev kidArgs : Scope := [("left", .tid), ("right", .tid), ("rule", .rule .ir)]

/-- A typed call or literal constructor. Field names on constructor
arguments belong to the reconstructed AST. -/
inductive Call : Scope → Kind → Type where
  /-- Out-of-bounds type ID. -/
  | absent : Call [] .tid
  /-- Parameter convention test. -/
  | binders : Call binderArgs .bool
  /-- Direct equality domain. -/
  | leaf : Call nodeArgs .bool
  /-- Child lookup. -/
  | child : Call childArgs .optional
  /-- All children. -/
  | children : Call nodeArgs .ids
  /-- Single recursive comparison. -/
  | kid : Call kidArgs .answer
  /-- Counted structural comparison. -/
  | kids : Call [("count", .size)] .answer
  /-- Counted nominal comparison. -/
  | nominal : Call [("count", .size)] .answer
  /-- Parameter reconstruction. -/
  | formal : Call [("binder", .binder .ir), ("ty", .tid)] .formal
  /-- Named type with replaced arguments. -/
  | named : Call [("slot", .path), ("args", .ids)] .node
  /-- Tuple. -/
  | tuple : Call [("items", .ids)] .node
  /-- Array. -/
  | array : Call [("len", .word), ("elem", .tid)] .node
  /-- Slice. -/
  | slice : Call [("elem", .tid)] .node
  /-- Owned buffer. -/
  | buf : Call [("elem", .tid)] .node
  /-- Shared reference. -/
  | view : Call [("elem", .tid)] .node
  /-- Exclusive reference. -/
  | mut : Call [("elem", .tid)] .node
  /-- SIMD vector. -/
  | simd : Call [("lane", .tid), ("width", .word)] .node
  /-- Function. -/
  | fn : Call [("params", .params), ("ret", .tid)] .node
  /-- Closure. -/
  | closure : Call [("params", .params), ("ret", .tid), ("forwards_fails", .bool)] .node

/-- Source declaration or constructor name. -/
def Call.name {Γ k} : Call Γ k → String
  | .absent => "ty_absent"
  | .binders => "ty_binders_same"
  | .leaf => "ty_leaf"
  | .child => "ty_child_at"
  | .children => "ty_children"
  | .kid => "Kid"
  | .kids => "Kids"
  | .nominal => "Nominal"
  | .formal => "SigParam"
  | .named => "Named"
  | .tuple => "Tuple"
  | .array => "Array"
  | .slice => "Slice"
  | .buf => "Buf"
  | .view => "View"
  | .mut => "Mut"
  | .simd => "Simd"
  | .fn => "Fn"
  | .closure => "Closure"

/-- Calls use parentheses. Constructors use their complete record syntax. -/
def Call.recordHead {Γ k} (c : Call Γ k) : Option Expr :=
  match c with
  | .absent | .binders | .leaf | .child | .children => none
  | .formal => some (.var c.name)
  | .kid | .kids | .nominal => some (.field (.var "TyStep") c.name)
  | .named | .tuple | .array | .slice | .buf | .view | .mut | .simd | .fn | .closure =>
    some (.field (.var "TyNode") c.name)

/-- Leaves of the expression tree. -/
inductive Const : Kind → Type where
  /-- Boolean literal. -/
  | bool (b : Bool) : Const .bool
  /-- Unsuffixed zero in size context. -/
  | zero : Const .size
  /-- Unsuffixed one in size context. -/
  | one : Const .size
  /-- Largest u32 before widening. -/
  | max : Const .word
  /-- No child at this index. -/
  | missing : Const .optional
  /-- Empty result vector. -/
  | empty : Const .ids
  /-- Calling convention. -/
  | convention (c : Convention) : Const .convention
  /-- Checker context. -/
  | rel (r : Rel) : Const .rel
  /-- Comparison policy. -/
  | rule (m : Module) (r : Rule) : Const (.rule m)
  /-- Shape mismatch. -/
  | differ : Const .answer
  /-- Immediate agreement. -/
  | same : Const .answer

/-- One-operand operations. -/
inductive Unary : Kind → Kind → Type where
  /-- Project a table's vector. -/
  | nodes : Unary .table .nodes
  /-- Zero-extend a u32. -/
  | wide : Unary .word .size
  /-- Ordinal constructor. -/
  | ofSize : Unary .size .tid
  /-- Ordinal accessor. -/
  | index : Unary .tid .size
  /-- Negation. -/
  | neg : Unary .bool .bool
  /-- Number of nodes. -/
  | nodeCount : Unary .nodes .size
  /-- Number of parameters. -/
  | paramCount : Unary .params .size
  /-- Number of IDs. -/
  | count : Unary .ids .size
  /-- Parameter convention. -/
  | mode : Unary .formal (.binder .ir)
  /-- Parameter type. -/
  | ty : Unary .formal .tid
  /-- Present child. -/
  | present : Unary .tid .optional
  /-- Copy a type or vector by its value. -/
  | clone (k : Kind) : Unary k k

/-- Strict operations on two arguments. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Ordinal equality. -/
  | eqSize : Binary .size .size .bool
  /-- Compare lengths. -/
  | neq : Binary .size .size .bool
  /-- Less than. -/
  | lt : Binary .size .size .bool
  /-- Beyond upper bound. -/
  | ge : Binary .size .size .bool
  /-- Count the return type after all parameters. -/
  | plus : Binary .size .size .size
  /-- Integer width ordering. -/
  | narrower : Binary .byte .byte .bool
  /-- Nonstrict width ordering. -/
  | noWider : Binary .byte .byte .bool
  /-- Array lengths, SIMD widths and variant ordinals. -/
  | eqWord : Binary .word .word .bool
  /-- Failure forwarding. -/
  | eqFlag : Binary .bool .bool .bool
  /-- Structural node equality. -/
  | eqNode : Binary .node .node .bool
  /-- Parameter mode equality. -/
  | eqBinder : Binary (.binder .ir) (.binder .ir) .bool
  /-- Create match subject. -/
  | pair : Binary .node .node .pair
  /-- Node lookup. -/
  | nodeAt : Binary .nodes .size .node
  /-- Type ID lookup. -/
  | atId : Binary .ids .size .tid
  /-- Parameter lookup. -/
  | paramAt : Binary .params .size .formal

/-- Patterns in the type library. -/
inductive Pattern : Kind → Scope → Type where
  /-- A typed single-node match. -/
  | node {Δ} (pattern : Node Δ) : Pattern .node Δ
  /-- Bindings on the left precede bindings on the right. -/
  | pair {l r} (left : Node l) (right : Node r) : Pattern .pair (l ++ r)
  /-- Wildcard for a pair. -/
  | any : Pattern .pair []
  /-- A comparison policy. -/
  | rule (r : Rule) : Pattern (.rule .ir) []
  /-- A checker context. -/
  | rel (r : Rel) : Pattern .rel []
  /-- One source convention. -/
  | binder (m : Module) (b : Binder) : Pattern (.binder m) []
  /-- Either non-read parameter. -/
  | writable : Pattern (.binder .checker) []
  /-- Present child in a while loop. -/
  | present : Pattern .optional [("child", .tid)]

/-- The only comprehension builds a vector of signature parameters. -/
inductive Collection : Kind → Kind → Type where
  /-- Ordered parameters. -/
  | params : Collection .formal .params

end Blood.Compiler.Types.Program
