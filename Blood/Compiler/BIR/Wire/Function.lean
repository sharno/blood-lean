import Blood.Compiler.BIR.Wire.Blocks
import Blood.Compiler.BIR.Wire.Counted

namespace Blood.Compiler.BIR.Wire
open Codec

/-- Function-level default policy. Operation-level choices are kept
separate since proof passes can refine them. -/
inductive Overflow where
  /-- Checked arithmetic. -/
  | trap
  /-- Modular arithmetic. -/
  | wrap
deriving Repr, DecidableEq

/-- Header of a solved function without an execution budget. -/
structure Header where
  /-- Resolved definition ordinal. -/
  ref : Id .reference
  /-- Forced inline. -/
  alwaysInline : Bool
  /-- Requested inline. -/
  inlineHint : Bool
  /-- Cold code. -/
  cold : Bool
  /-- Forced out of line. -/
  inlineNever : Bool
  /-- Optional default arithmetic policy. -/
  overflow : Option Overflow
deriving Repr, DecidableEq

/-- The budget option must be absent. -/
def header : Codec Header :=
  let policy : Codec Overflow := enumeration [.trap, .wrap]
  (idOf .reference ⊗ flag ⊗ flag ⊗ flag ⊗ flag.before [0] ⊗ policy.optional).record
    (fun (r, a, h, c, n, m) => ⟨r, a, h, c, n, m⟩)
    (fun h => (h.ref, h.alwaysInline, h.inlineHint, h.cold, h.inlineNever, h.overflow))

/-- An exact signature and the associated executable blocks. -/
structure Code where
  /-- Ordered incoming parameters. -/
  params : List Param
  /-- Module type of the return value. -/
  result : Id .type
  /-- Local and temporary storage. -/
  slots : List Slot
  /-- Register type table. -/
  regs : List (Id .type)
  /-- Body of the function, starting at block zero. -/
  blocks : List Block
deriving Repr, DecidableEq

/-- The signature precedes all code and labels. -/
def code (v : Version) : Codec Code :=
  (param.vector ⊗ idOf .type ⊗ (slot v).vector ⊗ (idOf .type).vector ⊗ block.vector).record
    (fun (p, t, s, r, b) => ⟨p, t, s, r, b⟩)
    (fun c => (c.params, c.result, c.slots, c.regs, c.blocks))

/-- Export and target metadata of a function. -/
structure Target where
  /-- Public export, if any. -/
  exportName : Option String
  /-- OS availability bits. -/
  mask : UInt8
  /-- Signal-safe wrapper request. -/
  signalSafe : Bool
  /-- Feature selector. -/
  features : Fin (2^16)
deriving Repr, DecidableEq

/-- No arena, failure enum, wired data, service dependencies, call
capabilities or call mutation rows in the current fragment. Each zero
is checked at its exact position. -/
def target : Codec Target :=
  after [0, 0, 0, 0, 0, 0] <|
    (text.optional ⊗ byte ⊗ flag ⊗ bounded (2^16)).record
      (fun (name, m, s, f) => ⟨name, m, s, f⟩)
      (fun t => (t.exportName, t.mask, t.signalSafe, t.features))

/-- Exact, solved function with both ownership tables present. -/
structure Function where
  /-- Solved liveness and slot-state rows. -/
  counted : Counted
  /-- Definition and arithmetic policy. -/
  header : Header
  /-- Signature, storage, registers and code. -/
  code : Code
  /-- Export and target. -/
  target : Target
  /-- Per-instruction and edge effects. -/
  frames : Frames
deriving Repr, DecidableEq

/-- Function frames are tagged 178. The two required presence
markers are those of counted ownership and exact frames. -/
def function (v : Version) : Codec Function :=
  (after [178, 1] counted ⊗ header ⊗ code v ⊗ target ⊗ after [1] frames).record
    (fun (c, h, b, t, f) => ⟨c, h, b, t, f⟩)
    (fun f => (f.counted, f.header, f.code, f.target, f.frames))

end Blood.Compiler.BIR.Wire
