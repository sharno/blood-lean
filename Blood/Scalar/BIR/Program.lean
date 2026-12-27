import Blood.Compiler.BIR.Wire.Sound
import Blood.Scalar.Recover

/-! A solved scalar instruction has its own check policy. An instruction
whose guard was removed has a stronger execution precondition than its
checked counterpart, even though both use the same graph action. -/
namespace Blood.Scalar.BIR
open Compiler Compiler.BIR

/-- A failed runtime check is observable. Violating a requirement on a
specialized instruction gives no result, including no trap. -/
inductive Guard where
  /-- The runtime handles a failure. -/
  | runtime
  /-- The optimizer relies on a proof of success. -/
  | required
deriving DecidableEq

/-- A physical instruction with its failure semantics retained. -/
structure Inst where
  /-- Scalar operation including its ownership transfer. -/
  op : Op
  /-- Whether failure would be outside the defined domain. -/
  guard : Guard
deriving DecidableEq

/-- Control flow is shared with the checked graph. -/
structure Block where
  /-- Evaluation order from the function frame. -/
  code : List Inst
  /-- The exact branch, jump or return. -/
  term : Term
deriving DecidableEq

/-- Restore guards for the reference graph semantics. -/
def Block.reference (b : Block) : Compiler.Block := ⟨b.code.map Inst.op, b.term⟩

/-- Read-only word values and borrowed slices occupy distinct slots. -/
inductive Formal where
  /-- A word parameter at the given type row. -/
  | word (ty : Wire.Id .type)
  /-- A slice and its element type. -/
  | slice (ty elem : Wire.Id .type)
deriving DecidableEq

/-- The original type row of a formal. -/
def Formal.typeId : Formal → Wire.Id .type
  | .word ty | .slice ty _ => ty

/-- Cover arbitrary element reads, independent of the caller's index. -/
def Formal.reads (i : Nat) : Formal → List ParamPath
  | .word _ => [⟨i, []⟩]
  | .slice .. => [⟨i, [.element]⟩]

/-- All information needed to execute and recheck this fragment. -/
structure Program where
  /-- Linked public name. -/
  name : String
  /-- Enclosing arithmetic policy. -/
  mode : Mode
  /-- Module type table. -/
  types : List Ty
  /-- Input order and types. -/
  params : List Formal
  /-- Physical register types including the slots reserved for spills. -/
  regs : List (Wire.Id .type)
  /-- Result type. -/
  result : Wire.Id .type
  /-- Blocks indexed from zero. -/
  blocks : List Block
deriving DecidableEq

/-- The ABI check also prevents unused extra inputs. -/
def Program.signature (p : Program) : Option ABI :=
  match p.params with
  | [.word _] => some .unary
  | [.word _, .word _] => some .binary
  | [.slice .., .word _] => some .slice
  | _ => none

/-- Reconstruct the only projection of this fragment from the address
and the already checked element type of the formal. -/
def Program.projection (p : Program) (i : Inst) : Option Projection := do
  let .read _ ⟨⟨.local arg, [.index idx]⟩, .value, .copy⟩ := i.op | none
  let .slice parent child ← p.params[arg]? | none
  return ⟨parent.index, .index idx, child.index⟩

/-- The corresponding graph has no calls, effects on argument storage
or exceptional payloads. Its read cover is checked again by ownership. -/
def Program.body (p : Program) : Body where
  types := p.types
  projections := p.blocks.flatMap fun b => b.code.filterMap p.projection
  binders := p.params.map fun _ => .view
  locals := p.params.map fun f => f.typeId.index
  temps := p.regs.map Wire.Id.index
  result := p.result.index
  entry := 0
  blocks := p.blocks.map Block.reference
  reads := p.params.zipIdx.map fun (f, i) => f.reads i
  changes := p.params.map fun _ => []
  origins := [[]]
  errors := []

end Blood.Scalar.BIR
