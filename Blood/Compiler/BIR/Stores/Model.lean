import Blood.Compiler.Overlap.Projection
import Blood.Compiler.Own.Vacancies.Export
import Blood.Prove.Source.Typed.Check

/-! Observations at the ownership verifier's indexed-store guard. The type
of a destination and the authorizing flow decision come from distinct
compiler passes. -/

namespace Blood.Compiler.BIR.Stores
open Overlap (Bir)
open Prove.Source.Typed (Verdict)

/-- The parts of a BIR place used by the guard. -/
structure Place where
  /-- Root slot. -/
  root : UInt32
  /-- Projection order, including index registers and bounds information. -/
  steps : List Bir
deriving DecidableEq

/-- The two errors raised by the indexed store checks. -/
inductive Rule where
  /-- Malformed root or unresolved linearity. -/
  | dimensions
  /-- A store into storage treated as occupied. -/
  | fillOccupied
deriving DecidableEq

/-- Projection of OwnInvalid onto the location and rule, omitting origin. -/
structure Fault where
  /-- BIR block ordinal. -/
  block : UInt32
  /-- Instruction within its block. -/
  inst : UInt32
  /-- First check which failed. -/
  rule : Rule
deriving DecidableEq

/-- The check's observed output. -/
abbrev Result := Verdict Fault

/-- Ownership notes which may accompany a StorePlace. -/
inductive Note where
  /-- No attached OwnershipOp. -/
  | plain
  /-- Marked Fill. -/
  | fill
  /-- Marked Replace. -/
  | replace
deriving DecidableEq

/-- A BIR store before guard evaluation. -/
structure Store where
  /-- Source block index in the instruction traversal. -/
  block : UInt64
  /-- Position in the block. -/
  inst : UInt64
  /-- Store destination. -/
  place : Place
  /-- Source register. -/
  src : UInt32
  /-- Independent of the operation tag. -/
  note : Note
deriving DecidableEq

/-- Column projection of checked.flow for the indexed writes. -/
structure Decision where
  /-- Index in CFG operation order. -/
  index : UInt32
  /-- Store classification. -/
  action : Own.Vacancies.Action
  /-- Membership in refill_ops. -/
  refill : Bool
deriving DecidableEq

/-- Input to the judge together with the result of running verify_bir_own. -/
structure Snapshot where
  /-- Indexed CFG writes before planning. -/
  decisions : List Decision
  /-- Type of each slot. -/
  slots : List UInt32
  /-- Raw linear_types column in module order. -/
  flags : List UInt8
  /-- All StorePlace operations in block and instruction order. -/
  stores : List Store
  /-- The verdict of the full ownership verifier. -/
  observed : Result
deriving DecidableEq

/-- Read each distinct payload field as a type id. -/
def hopTy : Bir → UInt32
  | .field _ t | .variant _ _ t | .unionField _ t | .deref t _ | .index _ t _ => t

/-- Identify an index anywhere in the path. -/
def isIndex : Bir → Bool
  | .index .. => true
  | .field .. | .variant .. | .unionField .. | .deref .. => false

/-- The last projection determines the destination even when the index
occurs earlier. The slot type is used for bare roots. -/
def Place.ty (p : Place) (slots : List UInt32) : Option UInt32 :=
  match p.steps.getLast? with
  | some s => some (hopTy s)
  | none => slots[p.root.toNat]?

/-- The actual helper's default for missing entries. -/
def kind (flags : List UInt8) (t : UInt32) : UInt8 := flags[t.toNat]?.getD 0

/-- A projected store is the only tag tested at this point. -/
inductive Tag where
  /-- Direct store. -/
  | whole
  /-- Destination has at least one hop. -/
  | projected
  /-- All tags unrelated to a store. -/
  | other
deriving DecidableEq

/-- Observation of the current instruction, after erasing irrelevant data. -/
inductive Op where
  /-- A StorePlace. -/
  | store (dst : Place)
  /-- All other BIR operations. -/
  | other
deriving DecidableEq

/-- The op_tag produced by the StorePlace arm of the place collector. -/
def Place.tag (p : Place) : Tag := if p.steps.isEmpty then .whole else .projected

/-- Report the instruction with exactly the verifier's narrowing casts. -/
def Store.fault (s : Store) (rule : Rule) : Fault := ⟨s.block.toUInt32, s.inst.toUInt32, rule⟩

/-- Independent specification of the linear-kind cases. -/
def classify (report : Rule → Fault) (k : UInt8) : Result :=
  if k = 1 then .failed (report .fillOccupied)
  else if k = 2 then .failed (report .dimensions)
  else .passed

/-- The guard considers only indexed stores and checks the root first. -/
def Store.judge (slots : List UInt32) (flags : List UInt8) (s : Store) : Option Result := do
  if !s.place.steps.any isIndex then return .passed
  if s.place.root.toNat ≥ slots.length then return .failed (s.fault .dimensions)
  return classify s.fault (kind flags (← s.place.ty slots))

end Blood.Compiler.BIR.Stores
