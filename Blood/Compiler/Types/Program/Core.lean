import Blood.Compiler.Types.Nested
import Blood.Prove.Source.Typed.Control.Eval

namespace Blood.Compiler.Types

/-- Constructor discriminant. This deliberately omits every payload,
as in a Blood tag pattern with no field bindings. -/
inductive Tag where
  /-- `TyNode.Unit`. -/
  | unit
  /-- `TyNode.Never`. -/
  | never
  /-- `TyNode.Bool`. -/
  | bool
  /-- `TyNode.Int`. -/
  | int
  /-- `TyNode.Float`. -/
  | float
  /-- `TyNode.Str`. -/
  | text
  /-- `TyNode.Named`. -/
  | named
  /-- `TyNode.Param`. -/
  | param
  /-- `TyNode.Slice`. -/
  | slice
  /-- `TyNode.Array`. -/
  | array
  /-- `TyNode.Tuple`. -/
  | tuple
  /-- `TyNode.Simd`. -/
  | simd
  /-- `TyNode.Buf`. -/
  | buf
  /-- `TyNode.Fn`. -/
  | fn
  /-- `TyNode.Closure`. -/
  | closure
  /-- `TyNode.View`. -/
  | view
  /-- `TyNode.Mut`. -/
  | mut
  /-- `TyNode.Variant`. -/
  | variant
  /-- `TyNode.Infer`. -/
  | infer
deriving DecidableEq

/-- The tag of every node, including unsealed inference variables. -/
def tag : Ty → Tag
  | .unit => .unit
  | .never => .never
  | .bool => .bool
  | .int .. => .int
  | .float .. => .float
  | .text => .text
  | .named .. => .named
  | .param .. => .param
  | .slice .. => .slice
  | .array .. => .array
  | .tuple .. => .tuple
  | .simd .. => .simd
  | .buf .. => .buf
  | .fn .. => .fn
  | .closure .. => .closure
  | .view .. => .view
  | .mut .. => .mut
  | .variant .. => .variant
  | .infer .. => .infer

/-- Preserve Blood's constructor spelling. -/
def Tag.spell : Tag → String
  | .unit => "Unit"
  | .never => "Never"
  | .bool => "Bool"
  | .int => "Int"
  | .float => "Float"
  | .text => "Str"
  | .named => "Named"
  | .param => "Param"
  | .slice => "Slice"
  | .array => "Array"
  | .tuple => "Tuple"
  | .simd => "Simd"
  | .buf => "Buf"
  | .fn => "Fn"
  | .closure => "Closure"
  | .view => "View"
  | .mut => "Mut"
  | .variant => "Variant"
  | .infer => "Infer"

/-- Calling convention in BIR. -/
inductive Convention where
  /-- Read-only parameter. -/
  | read
  /-- Writable in place. -/
  | inout
  /-- Owned by the callee. -/
  | move
deriving DecidableEq

end Blood.Compiler.Types

namespace Blood.Compiler.Types.Program
open Surface (Expr)

/-- Qualify a compiler-IR name when used by the checker. -/
inductive Module where
  /-- Same namespace. -/
  | ir
  /-- Import from blood. -/
  | checker
deriving DecidableEq

/-- Source spelling of a qualified name. -/
def Module.name (m : Module) (s : String) : String :=
  match m with
  | .ir => s
  | .checker => "blood." ++ s

/-- Reference an enum from either namespace. -/
def enumName (m : Module) (s : String) : Expr :=
  match m with
  | .ir => .var s
  | .checker => .field (.var "blood") s

/-- The actual types, including raw ordinals before validation. -/
inductive Kind where
  /-- Truth value. -/
  | bool
  /-- Integer width in bits. -/
  | byte
  /-- Array length, SIMD width or variant ordinal. -/
  | word
  /-- A vector index or length. -/
  | size
  /-- A type ID. -/
  | tid
  /-- The result of a partial child query. -/
  | optional
  /-- Ordered type IDs. -/
  | ids
  /-- An individual type node. -/
  | node
  /-- Pair scrutinized by the dispatch. -/
  | pair
  /-- Type-node vector. -/
  | nodes
  /-- Type table. -/
  | table
  /-- Dependency path. -/
  | path
  /-- Parameter mode with its qualification. -/
  | binder (m : Module)
  /-- BIR calling convention. -/
  | convention
  /-- Parameter of a function type. -/
  | formal
  /-- Sequence of function parameters. -/
  | params
  /-- The three policies with qualification. -/
  | rule (m : Module)
  /-- Checker relation. -/
  | rel
  /-- One comparison response. -/
  | answer
deriving DecidableEq

/-- A path of nested lexical scopes. -/
abbrev Scope := List (String × Kind)

/-- Internal name resolution and number domains are distinct.
Lengths are natural numbers at this boundary. -/
abbrev Value : Kind → Type
  | .bool => Bool
  | .byte | .word | .size | .tid => Nat
  | .optional => Option Nat
  | .ids => List Nat
  | .node => Ty
  | .pair => Ty × Ty
  | .nodes | .table => List Ty
  | .path => Path
  | .binder _ => Binder
  | .convention => Convention
  | .formal => Binder × Nat
  | .params => List (Binder × Nat)
  | .rule _ => Rule
  | .rel => Rel
  | .answer => Answer

/-- Type spellings in a checked declaration. -/
def spell : Kind → Surface.Ty
  | .bool => .named "bool"
  | .byte => .named "u8"
  | .word => .named "u32"
  | .size => .named "u64"
  | .tid => .named "TyId"
  | .optional => .app "Option" (.named "TyId")
  | .ids => .app "Vec" (.named "TyId")
  | .node => .named "TyNode"
  | .pair => .pair (.named "TyNode") (.named "TyNode")
  | .nodes => .app "Vec" (.named "TyNode")
  | .table => .named "Types"
  | .path => .named "SlotPath"
  | .binder m => .named (m.name "Binder")
  | .convention => .named "compiler.ParamConvention"
  | .formal => .named "SigParam"
  | .params => .app "Vec" (.named "SigParam")
  | .rule m => .named (m.name "ViewRule")
  | .rel => .named "Rel"
  | .answer => .named "TyStep"

/-- Reference to an IR constructor. -/
def ctor (t : Tag) : Expr := .field (.var "TyNode") t.spell

end Blood.Compiler.Types.Program
