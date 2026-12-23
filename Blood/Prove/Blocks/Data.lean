import Blood.Prove.Source.Locals
import Blood.Surface.Syntax

/-! Types shared by the two graph programs. A block identifier and the
position of an edge in a predecessor buffer have the same source type
u64. Their mathematical interpretation is a natural number. The entry
conditions and the checked primitives enforce the machine bounds. -/
namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

/-- A decorated sort key. Comparison considers only the rank. -/
structure Ranked where
  /-- Reverse postorder rank of the block. -/
  rank : UInt32
  /-- Original block identifier. -/
  block : Nat
deriving Repr, DecidableEq

/-- Stamp buffer together with its next unused epoch. -/
structure Stamps where
  /-- All cells, including any space beyond the current vertex count. -/
  cells : List UInt32
  /-- Exclusive upper bound on issued marks. -/
  epoch : UInt32
deriving Repr, DecidableEq

/-- Projection of DiffScratch to the three fields used by dom_between_with. -/
structure Scratch where
  /-- Reused across invocations including changes in graph size. -/
  stamps : Stamps
  /-- Work list in push order, with the next block at the end. -/
  stack : List Nat
  /-- Distinct blocks in discovery order. -/
  nodes : List Nat
deriving Repr, DecidableEq

/-- Source types for block ordering and traversal. -/
inductive Ty where
  /-- Boolean condition. -/
  | bool
  /-- Mark, offset or rank. -/
  | word
  /-- Block id, length or position. -/
  | size
  /-- Optional stop vertex. -/
  | stop
  /-- Three-way comparison result. -/
  | ordering
  /-- Constructor type of the sort keys. -/
  | entry
  /-- Receiver type inside the Ord implementation. -/
  | self
  /-- Buffer of u32. -/
  | buffer
  /-- Vector of u64. -/
  | ids
  /-- Vector of decorated keys. -/
  | rows
  /-- Exclusive parameter holding the reusable traversal state. -/
  | scratch
deriving Repr, DecidableEq

/-- Semantic value of a local or parameter. -/
@[reducible] def Ty.Value : Ty → Type
  | .bool => Bool
  | .word => UInt32
  | .size => Nat
  | .stop => Option Nat
  | .ordering => Ordering
  | .entry | .self => Ranked
  | .buffer => List UInt32
  | .ids => List Nat
  | .rows => List Ranked
  | .scratch => Scratch

/-- Signatures for the shared source parser. -/
def Ty.syntaxOf : Ty → Surface.Ty
  | .bool => .named "bool"
  | .word => .named "u32"
  | .size => .named "u64"
  | .stop => .app "Option" (.named "u64")
  | .ordering => .named "Ordering"
  | .entry => .named "RankedBlock"
  | .self => .named "Self"
  | .buffer => .app "buf" (.named "u32")
  | .ids => .app "Vec" (.named "u64")
  | .rows => .app "Vec" (.named "RankedBlock")
  | .scratch => .mutable (.named "DiffScratch")

/-- Stack of typed source names. -/
abbrev Context := List (String × Ty)

/-- Value environment of a graph routine. -/
abbrev Env := Environment Ty.Value

/-- Reading a local requires a lexical resolution proof. -/
def localRef {Γ : Context} {t : Ty} (name : String)
    (found : (resolve name t Γ).isSome = true := by decide) : Ref name t Γ :=
  (resolve name t Γ).get found

/-- Translate back to a declaration, including the parameter modes. -/
def header (visibility : Surface.Visibility) (name : String) (Γ : Context)
    (result : Ty) (body : Surface.Expr) : Surface.Function :=
  ⟨visibility, name, Γ.map (fun p => (p.1, p.2.syntaxOf)), result.syntaxOf, body⟩

end Blood.Prove.Blocks
