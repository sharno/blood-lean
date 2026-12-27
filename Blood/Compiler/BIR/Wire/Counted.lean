import Blood.Compiler.BIR.Wire.Schema

namespace Blood.Compiler.BIR.Wire
open Codec

/-- Initialization at the start of a block. -/
inductive Status where
  /-- Vacant. -/
  | uninit
  /-- Present. -/
  | init
  /-- Predecessors need not agree. -/
  | maybe
deriving Repr, DecidableEq

/-- The scalar spelling used by changes, as opposed to encoded runs. -/
def status : Codec Status := enumeration [.uninit, .init, .maybe]

/-- A positive-length run. Two bits of its u64 hold the tag. -/
structure Run where
  /-- Positions after the first, so a zero-length run is impossible. -/
  additional : Fin (2^62)
  /-- Status shared by every member. -/
  state : Status
deriving Repr, DecidableEq

/-- The dense slot count, computed without expanding the run. -/
def Run.size (r : Run) := r.additional.val + 1

/-- Value of the two low bits. The fourth possible tag is reserved. -/
def Status.tag : Status → Nat
  | .uninit => 0
  | .init => 1
  | .maybe => 2

/-- Layout of the compressed length and tag. -/
def Run.code (r : Run) : Word :=
  ⟨4 * r.additional.val + r.state.tag, by
    have hi := r.additional.isLt
    cases r.state <;> simp only [Status.tag] <;> omega⟩

/-- Reject tag 3 before any use of the encoded length. -/
def Run.parse (n : Word) : Option Run := do
  let state ← match n.val % 4 with
    | 0 => some Status.uninit
    | 1 => some Status.init
    | 2 => some Status.maybe
    | _ => none
  return ⟨⟨n.val / 4, by have hi := n.isLt; omega⟩, state⟩

theorem Run.roundtrip (r : Run) : parse r.code = some r := by
  have div : r.code.val / 4 = r.additional.val := by
    simp only [code]
    cases r.state <;> simp only [Status.tag] <;> omega
  have mod : r.code.val % 4 = r.state.tag := by
    simp only [code]
    cases r.state <;> simp only [Status.tag] <;> omega
  obtain ⟨n, state⟩ := r
  cases state <;> simp [parse, mod, div, Status.tag]

/-- One entry word is canonical in both its varint and its payload. -/
def run : Codec Run := word.refineAs Run.parse Run.code

/-- Consecutive runs cannot be merged. -/
def Canonical (runs : List Run) : Prop := ∀ pair ∈ runs.zip runs.tail, pair.1.state ≠ pair.2.state

instance (runs : List Run) : Decidable (Canonical runs) := by unfold Canonical; infer_instance

/-- The dense interpretation is used in specifications. The reader
compares lengths symbolically even for a maliciously large run. -/
def expand (runs : List Run) := runs.flatMap fun r => List.replicate r.size r.state

theorem expand_length (runs : List Run) : (expand runs).length = (runs.map Run.size).sum := by
  induction runs with
  | nil => rfl
  | cons r rest ih => simp [expand, List.flatMap_cons] at ih ⊢

/-- Flags for a register or a slot in the solved ownership table. -/
structure Flags where
  /-- Borrowed reference-counted value. -/
  borrowed : Bool
  /-- Storage must begin at zero. -/
  zero : Bool
deriving Repr, DecidableEq

/-- Two single-byte flags in declaration order. -/
def flags : Codec Flags := (flag ⊗ flag).record (fun (a, b) => ⟨a, b⟩) (fun f => (f.borrowed, f.zero))

/-- Ordinals and initialization changes for one instruction. -/
structure InstState where
  /-- Registers no longer live after the operation. -/
  dead : List (Id .reg)
  /-- Last uses that occur once. -/
  single : List (Id .reg)
  /-- Result with no use. -/
  unused : Option (Id .reg)
  /-- Slot updates in strictly increasing order. -/
  changes : List (Id .slot × Status)
deriving Repr, DecidableEq

/-- Ownership data of a block, kept compressed. -/
structure BlockState where
  /-- Registers dead on entry. -/
  dead : List (Id .reg)
  /-- Initial status of every slot. -/
  entry : List Run
  /-- One row per operation. -/
  insts : List InstState
deriving Repr, DecidableEq

/-- The solved ownership table that precedes a function body. -/
structure Counted where
  /-- Per-register flags. -/
  regs : List Flags
  /-- Per-slot flags. -/
  slots : List Flags
  /-- Block rows in control-flow order. -/
  blocks : List BlockState
deriving Repr, DecidableEq

/-- Decoded without assuming that the rows describe the code correctly. -/
def instState : Codec InstState :=
  ((idOf .reg).vector ⊗ (idOf .reg).vector ⊗ (idOf .reg).optional ⊗ (idOf .slot ⊗ status).vector).record
    (fun (d, s, u, c) => ⟨d, s, u, c⟩) (fun i => (i.dead, i.single, i.unused, i.changes))

/-- Check the runs when reading each block. -/
def blockState : Codec BlockState :=
  ((idOf .reg).vector ⊗ run.vector.restrict (fun rs => decide (Canonical rs)) ⊗ instState.vector).record
    (fun (d, e, i) => ⟨d, e, i⟩) (fun b => (b.dead, b.entry, b.insts))

/-- The counted form has three parallel tables. -/
def counted : Codec Counted :=
  (flags.vector ⊗ flags.vector ⊗ blockState.vector).record
    (fun (r, s, b) => ⟨r, s, b⟩) (fun v => (v.regs, v.slots, v.blocks))

end Blood.Compiler.BIR.Wire
