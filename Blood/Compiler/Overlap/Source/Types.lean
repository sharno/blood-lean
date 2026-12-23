import Blood.Prove.Source.Typed.Block
import Blood.Compiler.Overlap.Projection

namespace Blood.Compiler.Overlap.Source
open Blood.Prove.Source (Environment Ref resolve)
open Blood.Prove.Source.Typed (Language Meaning Annotation Iteration iterate)

/-- The two consumers that project into the shared vocabulary. -/
inductive Side where
  /-- Typed control-flow graph. -/
  | cfg
  /-- Lower-level Blood IR. -/
  | bir
deriving DecidableEq

/-- The reference procedure takes keys directly. Each consumer scans
its own representation and projects just the current position. -/
inductive Chain where
  /-- A sequence of normalized keys. -/
  | keys
  /-- A sequence to be compared through its projection. -/
  | raw (side : Side)
deriving DecidableEq

/-- The actual steps carried in one representation. -/
abbrev Chain.Step : Chain → Type
  | .keys => Key
  | .raw .cfg => CfgStep
  | .raw .bir => Bir

/-- A place has the root type of its own intermediate language. -/
abbrev Side.Root : Side → Type
  | .cfg => Compiler.Root
  | .bir => UInt32

/-- Unread metadata of a place is not included. All metadata of a BIR
projection is included, even though identity only uses some fields. -/
structure Location (s : Side) where
  /-- An SSA slot or a graph root. -/
  root : s.Root
  /-- Steps in root-to-leaf order. -/
  steps : List (Chain.raw s).Step

/-- Types of parameters, expressions and pattern bindings. -/
inductive Kind where
  /-- A truth value. -/
  | bool
  /-- A discriminant in the custom PathStep equality. -/
  | byte
  /-- A field or variant ordinal, widened to a natural number. -/
  | ordinal
  /-- An unconverted BIR field number. -/
  | field64
  /-- A range bound, slice length or index. -/
  | size
  /-- A CFG temporary. -/
  | temp
  /-- An index register. -/
  | register
  /-- An optional register retained for a hole. -/
  | optional
  /-- An unqualified PathStep in the local Eq instance. -/
  | self
  /-- One pair of normalized keys for the disjointness match. -/
  | pair
  /-- One of the four possible comparison outcomes. -/
  | verdict
  /-- A projection, including an optional register. -/
  | hole
  /-- Full place in a particular IR. -/
  | place (s : Side)
  /-- The root of that place. -/
  | root (s : Side)
  /-- A place's owned vector, before view_of. -/
  | vector (s : Side)
  /-- A read-only slice argument. -/
  | slice (c : Chain)
  /-- A projection in any of the three representations. -/
  | step (c : Chain)
deriving DecidableEq

/-- Unqualified abbreviation for steps_overlap's element type. -/
abbrev key := Kind.step .keys

/-- Runtime types of all supported primitive operands. -/
abbrev Value : Kind → Type
  | .bool => Bool
  | .byte => UInt8
  | .ordinal | .size => Nat
  | .field64 => UInt64
  | .temp => Temp
  | .register => UInt32
  | .optional => Option UInt32
  | .self => Key
  | .pair => Key × Key
  | .verdict => Verdict
  | .hole => Hole
  | .place s => Location s
  | .root s => s.Root
  | .vector s => List (Chain.raw s).Step
  | .slice c => List c.Step
  | .step c => c.Step

/-- The exact type of a step in a signature. -/
def Chain.spell : Chain → Surface.Ty
  | .keys => .named "blood.PathStep"
  | .raw .cfg => .named "blood.cfg.Step"
  | .raw .bir => .named "compiler.BirProj"

/-- Included in the erased function, also at annotated local bindings. -/
def spelling : Kind → Surface.Ty
  | .bool => .named "bool"
  | .byte => .named "u8"
  | .ordinal | .register | .root .bir => .named "u32"
  | .size | .field64 => .named "u64"
  | .temp => .named "blood.cfg.TempId"
  | .optional => .app "Option" (.named "u32")
  | .self => .named "PathStep"
  | .pair => .pair (.named "blood.PathStep") (.named "blood.PathStep")
  | .verdict => .named "Overlap"
  | .hole => .named "HoleStep"
  | .place .cfg => .named "blood.cfg.Place"
  | .place .bir => .named "compiler.BirPlace"
  | .root .cfg => .named "blood.cfg.Root"
  | .vector s => .app "Vec" (Chain.raw s).spell
  | .slice c => .slice c.spell
  | .step c => c.spell

/-- Dependencies between the original bodies, left partial so an
unlinked function can never silently answer a call. -/
structure Imports where
  /-- The defined Eq instance for PathStep. -/
  eq : Key → Key → Option Bool
  /-- Structural decision for two steps. -/
  split : Key → Key → Option Bool
  /-- Reference scan. -/
  compare : List Key → List Key → Option Verdict
  /-- Projection of a raw step. -/
  project : (s : Side) → (Chain.raw s).Step → Option Key
  /-- The projected slice decision. -/
  alias : (s : Side) → List (Chain.raw s).Step → List (Chain.raw s).Step → Option Bool

/-- With no definitions imported, every attempted call fails. -/
def empty : Imports := ⟨fun _ _ => none, fun _ _ => none, fun _ _ => none,
  fun _ _ => none, fun _ _ _ => none⟩

/-- A lexical scope. -/
abbrev Scope := List (String × Kind)

/-- The full ordered collection of values in scope. -/
abbrev Env := Environment Value

end Blood.Compiler.Overlap.Source
