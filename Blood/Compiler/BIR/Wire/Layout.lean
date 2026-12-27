import Blood.Compiler.BIR.Wire.Evidence

namespace Blood.Compiler.BIR.Wire
open Codec

/-- Edges, including a final edge for a terminating instruction. -/
def Terminator.edges : Terminator → Nat
  | .jump .. | .ret .. | .trap .. | .interrupt .. => 1
  | .branch .. => 2
  | .switch _ _ cases _ => cases.length + 1

/-- The parameter convention determines which kinds of storage may
be used for a formal. -/
def SlotKind.accepts : SlotKind → Convention → Bool
  | .paramValue | .paramBorrow => fun mode => mode == .read
  | .paramSink => fun mode => mode == .move
  | .paramInout => fun mode => mode == .inout
  | .localVar | .temp => fun _ => false

namespace Layout

/-- Each field in the physical table has one name and a valid child
type. The nominal identity points at a layout, never a callable. -/
def recordOK (m : Module) (d : RecordDef) : Bool :=
  (m.refs[d.ref.index]? matches some (.layout _)) &&
  (d.fields.map Field.name).Nodup && d.fields.all fun f => f.ty.index < m.types.length

/-- Every definition is unique and the layout order covers exactly
those definitions. References are compared as table indices. -/
def recordsOK (m : Module) : Bool :=
  let refs := m.records.map RecordDef.ref
  refs.Nodup && decide (m.order.Perm refs) && m.records.all (recordOK m)

/-- Type edges are backwards, including elements of product types. -/
def earlier (m : Module) (pos : Nat) : Node → Bool
  | .unit | .bool | .scalar .. | .text => true
  | .record ref => (m.records.map RecordDef.ref).contains ref
  | .sum _ => false
  | .tuple items => items.all fun i => i.index < pos
  | .array elem _ | .slice elem | .buffer elem | .view elem | .mutable elem => elem.index < pos

namespace Tables

/-- Formal type, convention and storage agree. -/
def param (t : Tables) (p : Param) : Bool :=
  t.ty p.ty && t.func.code.slots[p.slot.index]?.any fun s =>
    s.ty == p.ty && s.kind.accepts p.mode

/-- Check type, slot identity and special temporary storage modes. -/
def storage (t : Tables) (pos : Nat) (s : Slot) : Bool :=
  s.id.index == pos && t.ty s.ty && match s.ownership with
    | .lendingTemp n => s.kind == .temp && t.loan n
    | .cellDrop => s.kind == .temp
    | .ordinary | .lexical => true

/-- Borrowing modes of the register tables agree with the loan domain. -/
def registerMode (t : Tables) (fl : Flags) : RegOwn → Bool
  | .plain | .owned => !fl.borrowed
  | .borrowed n => fl.borrowed && t.loan n
  | .permanent => fl.borrowed

/-- Counted slot borrowing is exactly lending-temporary ownership. -/
def slotMode (fl : Flags) : SlotOwn → Bool
  | .lendingTemp .. => fl.borrowed
  | .ordinary | .lexical | .cellDrop => !fl.borrowed

/-- Compare all three copies of slot and register information. -/
def modes (t : Tables) : Bool :=
  numbered t.storage t.func.code.slots &&
  t.func.frames.slots == t.func.code.slots.map Slot.ownership &&
  aligned slotMode t.func.counted.slots t.func.frames.slots &&
  aligned t.registerMode t.func.counted.regs t.func.frames.regs &&
  t.func.frames.flags.all t.location

/-- The exit use exists exactly on a return, with an ownership transfer
exactly for an owned result. -/
def exitUse (t : Tables) (result : Option Use) : Terminator → Bool
  | .ret r _ => t.reg r && t.func.frames.regs[r.index]?.any fun mode =>
      result == some (if mode == .owned then .consume r else .inspect r)
  | .jump dst => result.isNone && t.label dst
  | .branch cond yes no _ => result.isNone && t.reg cond && t.label yes && t.label no
  | .switch discr _ cases other => result.isNone && t.reg discr && t.label other &&
      cases.all fun entry => t.label entry.2
  | .trap .. | .interrupt .. => result.isNone

/-- Each instruction has one pair of before/after lists of lifetime events. -/
def around (t : Tables) (i : Instruction) (events : List Effect × List Effect) : Bool :=
  t.consistent i && events.1.all t.event && events.2.all t.event

/-- The executable block and exact frame have corresponding successors. -/
def blockFrame (t : Tables) (b : Block) (frame : BlockEffects) : Bool :=
  aligned t.around b.insts frame.insts &&
  t.exitUse frame.result b.term && frame.edges.length == b.term.edges &&
  frame.edges.all fun events => events.all t.event

/-- Function-local checks use the function's own tables and the enclosing
module's type and reference domains. -/
def valid (t : Tables) : Bool :=
  t.ty t.func.code.result && t.func.code.regs.all t.ty && t.func.code.params.all t.param &&
  (t.func.code.params.map Param.slot).Nodup && 0 < t.blocks &&
  numbered (fun pos b => b.id.index == pos) t.func.code.blocks &&
  t.counts && t.modes && aligned t.blockFrame t.func.code.blocks t.func.frames.blocks

end Tables

/-- Check positions and distinct defined callees before inspecting
the body. The entry ordinal must name an actual definition. -/
def body (m : Module) (ref : Id .reference) (f : Function) : Bool :=
  f.header.ref == ref && (m.refs[ref.index]? matches some (.callee _)) &&
  (Tables.mk m f).valid

/-- Structural acceptance is separate from behavioral checking. -/
def valid (m : Module) : Bool :=
  m.types.length < 2^32 && m.refs.length < 2^32 && recordsOK m &&
  numbered (earlier m) m.types &&
  m.names.all (fun name => name.1.index < m.refs.length) &&
  m.definitions.Nodup && m.definitions.contains m.entry &&
  aligned (body m) m.definitions m.functions

end Layout

/-- A decoded file with verified table relationships. -/
structure Checked (abi : ABI) (bytes : Bytes) where
  /-- The independently decoded syntax. -/
  program : Module
  /-- Exact correspondence with the given bytes. -/
  parsed : decode abi bytes = some program
  /-- Cross-table checks, including ownership evidence. -/
  layout : Layout.valid program = true

/-- Validation yields proof-carrying input for the next phase. -/
def check (abi : ABI) (bytes : Bytes) : Option (Checked abi bytes) :=
  match decoded : decode abi bytes with
  | none => none
  | some m =>
    if ok : Layout.valid m = true then some ⟨m, decoded, ok⟩ else none

end Blood.Compiler.BIR.Wire
