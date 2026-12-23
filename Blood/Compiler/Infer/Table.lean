import Blood.Compiler.Types.Node

/-! Mutable columns of compiler/check/types/infer.blood. Slots and ranks
are separate vectors. Only the undo and mark stacks are stored in reverse
order, so their heads denote the last entries of the Blood vectors. -/
namespace Blood.Compiler.Infer

/-- A row in the inference variable table. -/
structure Var where
  /-- Index after applying blood.Ordinal.index. -/
  index : Nat
deriving DecidableEq, Repr

/-- A handle in the separate body type table. -/
structure TypeId where
  /-- Position in types.nodes. -/
  index : Nat
deriving DecidableEq, Repr

/-- Stable identity of a diagnostic site and its origin in the checker.
The interpretation treats both as opaque data. -/
structure Origin where
  /-- Original source location. -/
  site : Nat
  /-- Expectation provenance. -/
  reason : Nat
deriving DecidableEq, Repr

/-- The literal payload is kept even when only the family matters. -/
inductive Constraint where
  /-- No numeric restriction. -/
  | general
  /-- Full split representation of the source integer. -/
  | intLit (high : Int64) (low : UInt64)
  /-- Floating-point representation. -/
  | floatLit (bits : UInt64)
deriving DecidableEq, Repr

/-- Union-find nodes are unbound roots, links or bound roots. -/
inductive Slot where
  /-- Expectation and literal family. -/
  | unbound (origin : Origin) (kind : Constraint)
  /-- Parent variable. -/
  | link (parent : Var)
  /-- Concrete head assigned to the variable. -/
  | bound (ty : TypeId)
deriving DecidableEq, Repr

/-- All fields that one undo record saves. -/
structure Cell where
  /-- State at the time of the write. -/
  slot : Slot
  /-- Union by rank uses an eight-bit counter. -/
  rank : UInt8
deriving DecidableEq, Repr

/-- Parallel vectors, with bounds checked separately. -/
structure Rows where
  /-- Links or representatives. -/
  slots : List Slot
  /-- Heights used by union. -/
  ranks : List UInt8
deriving DecidableEq, Repr

namespace Rows

/-- Read the two vectors at a common position. -/
def read (r : Rows) (i : Nat) : Option Cell := do
  return ⟨← r.slots[i]?, ← r.ranks[i]?⟩

/-- Physical update, only used after a successful joint lookup. -/
def set (r : Rows) (i : Nat) (c : Cell) : Rows :=
  ⟨r.slots.set i c.slot, r.ranks.set i c.rank⟩

variable {r : Rows} {i j : Nat} {prev : Cell}

theorem read_iff : r.read i = some prev ↔
    r.slots[i]? = some prev.slot ∧ r.ranks[i]? = some prev.rank := by
  cases prev
  simp [read, Option.bind_eq_some_iff]

theorem bounds (hit : r.read i = some prev) : i < r.slots.length ∧ i < r.ranks.length := by
  obtain ⟨a, b⟩ := read_iff.mp hit
  obtain ⟨left, _⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨right, _⟩ := List.getElem?_eq_some_iff.mp b
  exact ⟨left, right⟩

theorem read_set (hit : r.read i = some prev) (c : Cell) : (r.set i c).read i = some c := by
  obtain ⟨a, b⟩ := bounds hit
  exact read_iff.mpr ⟨List.getElem?_set_self a, List.getElem?_set_self b⟩

theorem other (ne : i ≠ j) (c : Cell) : (r.set i c).read j = r.read j := by
  simp [set, read, List.getElem?_set_ne ne]

theorem restore (hit : r.read i = some prev) (c : Cell) : (r.set i c).set i prev = r := by
  obtain ⟨a, b⟩ := read_iff.mp hit
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj, same⟩ := List.getElem?_eq_some_iff.mp b
  simp [set, ← eq, ← same]

end Rows

/-- A saved pair of values and their common index. -/
structure Undo where
  /-- Index into the slot and rank vectors. -/
  index : Nat
  /-- Values before writing. -/
  prior : Cell
deriving DecidableEq, Repr

/-- A mark is a trail offset, not a unique identity. -/
structure Mark where
  /-- Number of saved rows at entry. -/
  trail : Nat
deriving DecidableEq, Repr

/-- Rollback changes these fields together, leaving the mark stack untouched
until the last undo entry has been restored. -/
structure Journal where
  /-- Current contents of the two mutable columns. -/
  rows : Rows
  /-- Newest undo entry first. -/
  undo : List Undo
deriving DecidableEq, Repr

/-- The part of InferTable used in a transaction. Inference has a separate
immutable mapping to the interned types and original expectation sites. -/
structure Table extends Journal where
  /-- One saved length for every open transaction, innermost first. -/
  marks : List Nat
deriving DecidableEq, Repr

/-- The initial table. -/
def Table.empty : Table := ⟨⟨⟨[], []⟩, []⟩, []⟩

/-- Variable lookup also consults two columns that never change on
compression, binding, union or rollback. -/
structure Arena where
  /-- Mutable representatives, ranks and transaction journal. -/
  table : Table
  /-- Canonical type node minted for each variable. -/
  tys : List TypeId
  /-- Original expectation for each variable, including non-roots. -/
  origins : List Origin
deriving DecidableEq, Repr

/-- Only an Infer node redirects type resolution through the variable
table. Every other constructor is a concrete head, even a view. -/
def variableOf : Ty → Option Var
  | .infer v => some ⟨v⟩
  | .unit | .never | .bool | .int .. | .float _ | .text | .named .. | .param _
  | .slice _ | .array .. | .tuple _ | .simd .. | .buf _ | .fn .. | .closure ..
  | .view _ | .mut _ | .variant .. => none

end Blood.Compiler.Infer
