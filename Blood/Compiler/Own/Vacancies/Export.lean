import Blood.Compiler.Dataflow.Certificate
import Blood.Compiler.Own.Numbers.Model
import Blood.Compiler.Own.Vacancies.Monotone
import Blood.Compiler.Own.Vacancies.Denote

namespace Blood.Compiler.Own.Vacancies
open Dataflow (Certificate Graph Marked Block)

/-- The store action recorded by the flow pass. -/
inductive Action where
  /-- Initialize unoccupied storage. -/
  | intoEmpty
  /-- Overwrite a possibly live value. -/
  | replaceOld
deriving DecidableEq

/-- The two independently observed columns of FlowResult. -/
structure Answer where
  /-- Membership in refill_ops. -/
  refill : Bool
  /-- Entry in store_actions. -/
  action : Action
deriving DecidableEq

/-- The indexed linear branch of store classification starts at ReplaceOld. -/
def answer (closed : Bool) : Answer := ⟨closed, if closed then .intoEmpty else .replaceOld⟩

/-- Projected compiler operations before any address comparison. -/
inductive Operation where
  /-- A consuming use with an element loan. -/
  | remove (place : Nat) (loan : LoanId) (op : OpId)
  /-- An indexed linear store with the compiler's reported results. -/
  | store (place : Nat) (op : OpId) (result : Answer)
deriving DecidableEq

/-- One proposed fixed-point row, together with the raw control edges. -/
structure Boundary where
  /-- The incoming vacancy slab for this block. -/
  incoming : Entry
  /-- Indexed operations in compiler order. -/
  code : List Operation
  /-- Successor labels in the mode table. -/
  next : List Nat
deriving DecidableEq

/-- Inputs and outputs captured in one invocation of solve_flow. -/
structure Snapshot where
  /-- Table before and after path interning. -/
  paths : Export
  /-- The mode pass's value identity column. -/
  names : List ValueId
  /-- CFG entry. -/
  entry : Nat
  /-- All block indices, including those outside the RPO traversal. -/
  blocks : List Boundary
deriving DecidableEq

/-- An indexed site includes at least one value name. -/
structure Site where
  /-- Place id in the original graph. -/
  place : Nat
  /-- Ownership path. -/
  path : Id
  /-- Name of the outermost index. -/
  first : ValueId
  /-- Remaining indices, in order. -/
  rest : List ValueId
deriving DecidableEq

/-- Slot for the source comparison. -/
def Site.slot (v : Site) : Slot := ⟨v.path, v.first :: v.rest⟩

theorem Site.indexed (v : Site) : v.slot.indices ≠ [] := List.cons_ne_nil _ _

/-- A resolved graph operation. The recorded answer never influences transfer. -/
inductive Instruction where
  /-- Insert a witness. -/
  | remove (v : Site) (loan : LoanId) (op : OpId)
  /-- Forget all witnesses at this site. -/
  | store (v : Site) (op : OpId) (result : Answer)
deriving DecidableEq

/-- Drop the observations, retaining exactly the transfer inputs. -/
def Instruction.event : Instruction → Event
  | .remove v l i => .remove ⟨v.slot, l, i⟩
  | .store v _ _ => .store v.slot

/-- Recover the original recorded operation. -/
def Instruction.raw : Instruction → Operation
  | .remove v l i => .remove v.place l i
  | .store v i a => .store v.place i a

namespace Snapshot

variable (t : Snapshot)

/-- Keep absent paths, missing names and unindexed places out of the checked graph. -/
def resolve (p : Nat) : Option Site := do
  let some ⟨path, v :: vs⟩ := Program.lookup t.paths.bindings t.paths.mapping t.names p | none
  return ⟨p, path, v, vs⟩

/-- Resolve the place by reading the exported inputs. -/
def instruction : Operation → Option Instruction
  | .remove p l i => (.remove · l i) <$> t.resolve p
  | .store p i a => (.store · i a) <$> t.resolve p

/-- No operation or successor can be dropped by a failed lookup. -/
def row (b : Boundary) : Option (Marked Instruction (List Row)) := do
  let code ← b.code.mapM t.instruction
  let input := match b.incoming with
    | .unseen => none
    | .reached xs => some xs
  return ⟨input, code, b.next⟩

/-- Decode all rows in their original order. -/
def decode : Option (Certificate Instruction (List Row)) :=
  (Certificate.mk t.entry) <$> t.blocks.mapM t.row

/-- Compare both outputs on every indexed store. -/
def agrees (xs : List Row) : Instruction → Bool
  | .remove .. => true
  | .store v _ reported =>
    decide (xs.length < 2^64) && reported == answer (refill xs v.slot).1

/-- The selected instructions use the same vacancy model as the source proofs. -/
def analysis : Dataflow.Analysis Instruction (List Row) where
  seed := []
  step xs i := step xs i.event
  covers := Covers
  refl := Covers.refl
  trans := Covers.trans
  mono h i := h.step i.event

/-- Every edge must leave its target physically unchanged. -/
def checker : Dataflow.Certificate.Checker Instruction (List Row) where
  seed := analysis.seed
  step := analysis.step
  covers xs ys := decide (xs.length + ys.length < 2^64) && join xs ys == xs
  accepts := agrees

/-- Check the entire path layout, then the reachable region and every store answer. -/
def check : Bool := t.paths.check &&
  t.paths.bindings.all (fun b => decide (b.place.steps.length < 2^64)) &&
  t.decode.any (·.check checker)

end Snapshot
end Blood.Compiler.Own.Vacancies
