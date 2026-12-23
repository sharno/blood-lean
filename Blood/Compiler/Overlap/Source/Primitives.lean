import Blood.Compiler.Overlap.Source.Types

namespace Blood.Compiler.Overlap.Source
open Blood.Prove.Source (Environment Ref resolve)
open Blood.Prove.Source.Typed (Language Meaning Annotation Iteration iterate)

/-- Literals and zero-argument constructors. -/
inductive Const : Kind → Type where
  /-- The start of a range. -/
  | zero : Const .size
  /-- Discriminant literal. -/
  | tag (n : UInt8) : Const .byte
  /-- Boolean literal. -/
  | truth (v : Bool) : Const .bool
  /-- Return a comparison result. -/
  | result (v : Verdict) : Const .verdict
  /-- No index register. -/
  | absent : Const .optional
  /-- Projection through a handle. -/
  | deref : Const key
  /-- A wildcard element. -/
  | element : Const key

/-- One primitive operation or unary call. -/
inductive Unary : Kind → Kind → Type where
  /-- Boolean negation. -/
  | invert : Unary .bool .bool
  /-- Read a slice length. -/
  | length {c} : Unary (.slice c) .size
  /-- Read a place's root. -/
  | root {s} : Unary (.place s) (.root s)
  /-- Select the graph or BIR vector. -/
  | steps {s} : Unary (.place s) (.vector s)
  /-- Borrow the full vector. -/
  | view {s} : Unary (.vector s) (.slice (.raw s))
  /-- Invoke cfg_step or bir_step. -/
  | project {s} : Unary (.step (.raw s)) key
  /-- Read a hole's base step. -/
  | base : Unary .hole key
  /-- Read a hole's optional index. -/
  | register : Unary .hole .optional
  /-- Extract and widen the ordinal of a temporary. -/
  | index : Unary .temp .size
  /-- Convert a 64-bit position to a register number. -/
  | narrow : Unary .size .register
  /-- Convert a BIR field to the 32-bit ordinal vocabulary. -/
  | ordinal : Unary .field64 .ordinal
  /-- Keep an index for a hole. -/
  | present : Unary .register .optional
  /-- Construct a record field step. -/
  | field : Unary .ordinal key
  /-- Construct a union field step. -/
  | unionField : Unary .ordinal key

/-- Two strict operands. Short-circuit operators live in the core. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Tuple constructor. -/
  | pair : Binary key key .pair
  /-- Tagged payload constructor. -/
  | variant : Binary .ordinal .ordinal key
  /-- Construct a hole from separate fields. -/
  | hole : Binary key .optional .hole
  /-- Ordered length comparison. -/
  | less : Binary .size .size .bool
  /-- End-of-scan equality. -/
  | lengths : Binary .size .size .bool
  /-- Field or variant inequality. -/
  | different : Binary .ordinal .ordinal .bool
  /-- Field or variant equality. -/
  | same : Binary .ordinal .ordinal .bool
  /-- Check the tag first in the custom Eq method. -/
  | tagsDiffer : Binary .byte .byte .bool
  /-- Checked slice lookup. -/
  | get {c} : Binary (.slice c) .size (.step c)
  /-- Apply the shared Eq method. -/
  | equal : Binary key key .bool
  /-- Compare index options. -/
  | registers : Binary .optional .optional .bool
  /-- Root equality in the corresponding IR. -/
  | roots {s} : Binary (.root s) (.root s) .bool
  /-- Call the structural decision. -/
  | split : Binary key key .bool
  /-- Call the reference scan. -/
  | compare : Binary (.slice .keys) (.slice .keys) .verdict
  /-- Call the corresponding CFG or BIR scan. -/
  | alias {s} : Binary (.slice (.raw s)) (.slice (.raw s)) .bool

/-- Pure interpretation of each literal. -/
def literal {k : Kind} : Const k → Value k
  | .zero => 0
  | .tag n => n
  | .truth v => v
  | .result v => v
  | .absent => none
  | .deref => .deref
  | .element => .element

/-- All imports are explicit. Primitive casts on ordinals use their
machine spelling. The projection theorem covers representable fields. -/
def unary (calls : Imports) {a b : Kind} : Unary a b → Value a → Option (Value b)
  | .invert, v => some (!v)
  | .length, xs => some xs.length
  | .root, p => some p.root
  | .steps, p => some p.steps
  | .view, xs => some xs
  | .project, x => calls.project _ x
  | .base, h => some h.key
  | .register, h => some h.index
  | .index, t => some t.raw.toNat
  | .narrow, n => some (UInt32.ofNat n)
  | .ordinal, n => some n.toUInt32.toNat
  | .present, i => some (some i)
  | .field, i => some (.field i)
  | .unionField, i => some (.unionField i)

/-- Evaluation of operators on two already evaluated operands. -/
def binary (calls : Imports) {a b c : Kind} :
    Binary a b c → Value a → Value b → Option (Value c)
  | .pair, l, r => some (l, r)
  | .variant, v, i => some (.payload v i)
  | .hole, x, i => some ⟨x, i⟩
  | .less, i, j => some (decide (i < j))
  | .lengths, i, j => some (decide (i = j))
  | .different, i, j => some (decide (i ≠ j))
  | .same, i, j => some (decide (i = j))
  | .tagsDiffer, i, j => some (decide (i ≠ j))
  | .get, xs, i => xs[i]?
  | .equal, x, y => calls.eq x y
  | .registers, x, y => some (decide (x = y))
  | @Binary.roots .cfg, x, y => some (decide (x = y))
  | @Binary.roots .bir, x, y => some (decide (x = y))
  | .split, x, y => calls.split x y
  | .compare, x, y => calls.compare x y
  | .alias, x, y => calls.alias _ x y

end Blood.Compiler.Overlap.Source
