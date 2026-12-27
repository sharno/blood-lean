import Blood.Compiler.Signature.Sources.Preserved
import Blood.Compiler.Signature.Vector.Execute

namespace Blood.Compiler.Signature.Sources.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Overlap (Key)
open Surface (Expr)

/-- Source classes are separate from the program variables that hold them. -/
inductive Kind where
  /-- A boolean expression. -/
  | bool
  /-- u64 vector length. -/
  | size
  /-- u32 argument, type slot or capture number. -/
  | input
  /-- One sequence of projected steps. -/
  | steps
  /-- A parameter path. -/
  | path
  /-- A scoped service number. -/
  | service
  /-- A five-way origin. -/
  | origin
  /-- The path buffers used in the four path partitions. -/
  | paths
  /-- A vector of service numbers. -/
  | services
  /-- Input batch or complete output row. -/
  | origins
deriving DecidableEq

/-- Parameter and local spelling in the compiler module. -/
def spell : Kind → Surface.Ty
  | .bool => .named "bool"
  | .size => .named "u64"
  | .input => .named "u32"
  | .steps => .app "Vec" (.named "blood.PathStep")
  | .path => .named "blood.ParamPath"
  | .service => .named "u16"
  | .origin => .named "blood.OriginSource"
  | .paths => .app "Vec" (.named "blood.ParamPath")
  | .services => .app "Vec" (.named "u16")
  | .origins => .app "Vec" (.named "blood.OriginSource")

/-- Denote paths and origins with the same types as the algebraic proofs. -/
abbrev Value : Kind → Type
  | .bool => Bool
  | .size | .input => Nat
  | .steps => List Key
  | .path => ParamPath
  | .service => Service
  | .origin => Origin
  | .paths => List ParamPath
  | .services => List Service
  | .origins => List Origin

/-- Exactly these element types can be appended and iterated over. -/
inductive Element : Kind → Kind → Type where
  /-- A path in a path vector. -/
  | path : Element .paths .path
  /-- A service in a u16 vector. -/
  | service : Element .services .service
  /-- A source in an origin list. -/
  | origin : Element .origins .origin

/-- Zero lengths and the three typed empty vectors. -/
inductive Literal : Kind → Type where
  /-- Length zero. -/
  | zero : Literal .size
  /-- A read-only bound with no associated place. -/
  | copied : Literal .origin
  /-- Ordinary path buffer. -/
  | paths : Literal .paths
  /-- Service buffer. -/
  | services : Literal .services
  /-- Output list. -/
  | origins : Literal .origins

/-- The path-like variants of OriginSource. -/
inductive Tag where
  /-- Argument storage. -/
  | storage
  /-- Existing references. -/
  | held
  /-- A type position. -/
  | slot
  /-- Captured value. -/
  | capture

/-- Constructors and pattern matching share the same tag meanings. -/
def Tag.make : Tag → ParamPath → Origin
  | .storage => .storage
  | .held => .held
  | .slot => .typeSlot
  | .capture => .callableEnv

/-- A type slot uses a different field name. -/
def Tag.field : Tag → String
  | .storage | .held | .capture => "input"
  | .slot => "slot"

/-- Qualified constructor name. -/
def Tag.name : Tag → String
  | .storage => "Storage"
  | .held => "Held"
  | .slot => "TypeSlot"
  | .capture => "CallableEnv"

/-- Single-argument expressions in the source merge. -/
inductive Unary : Kind → Kind → Type where
  /-- Length of a vector. -/
  | count {a b} (elem : Element a b) : Unary a .size
  /-- Parameter number. -/
  | input : Unary .path .input
  /-- Path projections. -/
  | steps : Unary .path .steps
  /-- Value copy of a step vector. -/
  | cloneSteps : Unary .steps .steps
  /-- Value copy of an origin. -/
  | clone : Unary .origin .origin
  /-- Fresh output with the given capacity. -/
  | reserve : Unary .size .origins
  /-- Service constructor. -/
  | service : Unary .service .origin
  /-- Single-entry batch. -/
  | single : Unary .origin .origins

/-- Two-argument expressions, including record constructors. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Test a vector length. -/
  | eq : Binary .size .size .bool
  /-- Equality of input numbers. -/
  | same : Binary .input .input .bool
  /-- Derived origin equality. -/
  | equals : Binary .origin .origin .bool
  /-- Duplicate detection. -/
  | contains : Binary .origins .origin .bool
  /-- Checked u64 addition for the output capacity. -/
  | add : Binary .size .size .size
  /-- Parameter record. -/
  | path : Binary .input .steps .path
  /-- One of the four path-bearing origin records. -/
  | make (tag : Tag) : Binary .input .steps .origin

/-- Formal and local bindings. -/
abbrev Scope := List (String × Kind)

/-- Exactly the two fields introduced by a path-bearing arm. -/
abbrev fields (tag : Tag) : Scope := [(tag.field, .input), ("steps", .steps)]

/-- Source patterns with their branch-local bindings. -/
inductive Pattern : Kind → Scope → Type where
  /-- Bind the two fields of a path source. -/
  | path (tag : Tag) : Pattern .origin (fields tag)
  /-- Bind a single service slot. -/
  | service : Pattern .origin [("slot", .service)]
  /-- Check the variant without binding the fields. -/
  | isHeld : Pattern .origin []
  /-- A copied value contributes no path or service. -/
  | copied : Pattern .origin []
  /-- The final fallback. -/
  | any : Pattern .origin []

/-- The one read-only dependency is the checked step prefix test. -/
inductive Call : Scope → Kind → Type where
  /-- Compare two projection sequences. -/
  | starts : Call [("a", .steps), ("b", .steps)] .bool

end Blood.Compiler.Signature.Sources.Program
