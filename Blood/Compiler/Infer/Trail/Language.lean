import Blood.Compiler.Infer.Trail.Operations
import Blood.Prove.Source.Typed.Control.Eval

namespace Blood.Compiler.Infer.Program
open Prove.Source.Typed (Language)
open Surface (Expr)

/-- The sorts used by the physical inference table. -/
inductive Kind where
  /-- Control-flow condition. -/
  | bool
  /-- Length, offset or physical index. -/
  | size
  /-- Byte rank. -/
  | rank
  /-- Union-find state. -/
  | slot
  /-- One rollback record. -/
  | undo
  /-- Handle returned by mark. -/
  | mark
  /-- Inference table. -/
  | table
  /-- Typed vector, in the order read by Blood. -/
  | vec (item : Kind)
deriving DecidableEq

/-- Types at the source boundary. -/
def spell : Kind → Surface.Ty
  | .bool => .named "bool"
  | .size => .named "u64"
  | .rank => .named "u8"
  | .slot => .named "InferState"
  | .undo => .named "InferUndo"
  | .mark => .named "InferMark"
  | .table => .named "InferTable"
  | .vec k => .app "Vec" (spell k)

/-- Runtime values keep undo entries and returned marks distinct. -/
abbrev Value : Kind → Type
  | .bool => Bool
  | .size => Nat
  | .rank => UInt8
  | .slot => Slot
  | .undo => Undo
  | .mark => Mark
  | .table => Table
  | .vec k => List (Value k)

/-- Vector fields, shared by reads, pushes, truncations and stores. -/
inductive Column : Kind → Type where
  /-- The current slot contents. -/
  | slots : Column .slot
  /-- The rank of each slot. -/
  | ranks : Column .rank
  /-- Saved rows. -/
  | undo : Column .undo
  /-- Stack of checkpoint offsets. -/
  | marks : Column .size

/-- Field names in InferTable. -/
def Column.name {k : Kind} : Column k → String
  | .slots => "slots"
  | .ranks => "ranks"
  | .undo => "undo"
  | .marks => "marks"

/-- All column reads expose forward vector order. -/
def Column.read {k : Kind} : Column k → Table → List (Value k)
  | .slots, t => t.rows.slots
  | .ranks, t => t.rows.ranks
  | .undo, t => t.undo.reverse
  | .marks, t => t.marks.reverse

/-- Only the written column changes. -/
def Column.write {k : Kind} : Column k → Table → List (Value k) → Table
  | .slots, t, xs => { t with rows.slots := xs }
  | .ranks, t, xs => { t with rows.ranks := xs }
  | .undo, t, xs => { t with undo := xs.reverse }
  | .marks, t, xs => { t with marks := xs.reverse }

theorem Column.round_trip {k : Kind} (c : Column k) (t : Table) :
    c.write t (c.read t) = t := by cases c <;> simp [read, write]

/-- Zero and one are the only unsuffixed numbers in the transaction code. -/
inductive Const : Kind → Type where
  /-- Empty length. -/
  | zero : Const .size
  /-- One-based subtraction. -/
  | one : Const .size

/-- Field and method reads. -/
inductive Unary : Kind → Kind → Type where
  /-- InferTable field. -/
  | column {k} (c : Column k) : Unary .table (.vec k)
  /-- Vector length. -/
  | len {k} : Unary (.vec k) .size
  /-- Length stored by the checkpoint. -/
  | trail : Unary .mark .size
  /-- Undo index. -/
  | index : Unary .undo .size
  /-- Prior slot. -/
  | slot : Unary .undo .slot
  /-- Prior rank. -/
  | rank : Unary .undo .rank

/-- Vector lookup and index arithmetic. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Row lookup. -/
  | get {k} : Binary (.vec k) .size k
  /-- Empty mark stack. -/
  | eq : Binary .size .size .bool
  /-- Open mark stack. -/
  | ne : Binary .size .size .bool
  /-- Undo pointer exceeds trail. -/
  | gt : Binary .size .size .bool
  /-- Subtraction allowed only with sufficient length. -/
  | sub : Binary .size .size .size

/-- Parameters and local bindings, in lexical order. -/
abbrev Scope := List (String × Kind)

/-- Record constructors. Each field has a unique type and source name. -/
inductive Make : Scope → Kind → Type where
  /-- InferTable with default initializers. -/
  | table : Make [] .table
  /-- Mark with the old trail length. -/
  | mark : Make [("trail", .size)] .mark
  /-- Save both components before modifying the table. -/
  | undo : Make [("index", .size), ("slot", .slot), ("rank", .rank)] .undo

/-- Record type at the constructor head. -/
def Make.name {Γ : Scope} {k : Kind} : Make Γ k → String
  | .table => "InferTable"
  | .mark => "InferMark"
  | .undo => "InferUndo"

/-- Each term erases to the tagged syntax parsed from the checker. -/
abbrev language : Language where
  Kind := Kind
  spell := spell
  truth := .bool
  size := .size
  Const := Const
  Unary := Unary
  Binary := Binary
  Call := Make
  name := Make.name
  recordHead := fun op => some (.var op.name)
  Pattern := fun _ _ => Empty
  pattern := Empty.elim
  constant := fun
    | .zero => .number "0"
    | .one => .number "1"
  unary := fun
    | .column c, x => .field x c.name
    | .len, x => .call (.field x "len") .nil
    | .trail, x => .field x "trail"
    | .index, x => .field x "index"
    | .slot, x => .field x "slot"
    | .rank, x => .field x "rank"
  binary := fun
    | .get, x, y => .index x y
    | .eq, x, y => .binary .eq x y
    | .ne, x, y => .binary .ne x y
    | .gt, x, y => .binary .gt x y
    | .sub, x, y => .binary .sub x y

/-- Terms in the inference vocabulary. -/
abbrev Term := Prove.Source.Typed.Term language

end Blood.Compiler.Infer.Program
