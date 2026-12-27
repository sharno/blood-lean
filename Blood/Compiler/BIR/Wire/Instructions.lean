import Blood.Compiler.BIR.Wire.Operators
import Blood.Compiler.BIR.Wire.Effects

namespace Blood.Compiler.BIR.Wire
open Codec

/-- Supported executable opcodes. Unknown instructions reject the
frame since arbitrary skipping would corrupt register and effect use. -/
inductive Operation where
  /-- Define a literal. -/
  | const (dst : Id .reg) (value : Literal)
  /-- Copy from a register. -/
  | copy (dst src : Id .reg)
  /-- Compute a binary value at an operand type. -/
  | binary (dst : Id .reg) (ty : Id .type) (op : Binary) (lhs rhs : Id .reg)
  /-- End a contract or consume a discarded register. -/
  | contractEnd
  /-- Save interrupt state. -/
  | unwindBegin (dst : Id .reg)
  /-- Restore interrupt state. -/
  | unwindEnd (prev : Id .reg)
  /-- Construct a record. -/
  | make (dst : Id .reg) (layout : Id .reference) (fields : List (Id .reg))
  /-- Read a place into a register. -/
  | load (dst : Id .reg) (source : Place)
  /-- Write a computed value. -/
  | store (target : Place) (src : Id .reg)
  /-- Release a slot. -/
  | drop (slot : Id .slot)
  /-- Transfer a slot into a register. -/
  | take (dst : Id .reg) (slot : Id .slot)
  /-- A dynamic bounds guard. -/
  | checkBounds (base : Place) (index : Id .reg)
  /-- Materialize text. -/
  | strConst (dst : Id .reg) (value : String)
  /-- Byte length of a string. -/
  | strLen (dst src : Id .reg)
  /-- A view of a range of string bytes. -/
  | strSlice (dst src lo hi : Id .reg) (test : Bounds)
  /-- Length of a slice stored in a place. -/
  | sliceLen (dst : Id .reg) (base : Place)
  /-- Direct call with explicit conventions. -/
  | call (dst : Id .reg) (callee : Id .reference) (args : List Argument)
deriving Repr, DecidableEq

/-- Tags are the zero-based indices of BirOp, including the gaps for
instructions outside this fragment. Each supported arm must prove its
own tag and payload spelling by reduction. -/
def operation : Codec Operation :=
  let reg := idOf .reg
  let lit := reg ⊗ literalValue
  let regs := reg ⊗ reg
  let bin := reg ⊗ idOf .type ⊗ binary ⊗ regs
  let record := reg ⊗ idOf .reference ⊗ reg.vector
  let read := reg ⊗ place
  let write := place ⊗ reg
  let take := reg ⊗ idOf .slot
  let slice := reg ⊗ reg ⊗ reg ⊗ reg ⊗ bounds
  let call := reg ⊗ idOf .reference ⊗ argument.vector
  tagged (fun
    | .const d v => 0 :: lit.pack (d, v)
    | .copy d r => 3 :: regs.pack (d, r)
    | .binary d t op x y => 5 :: bin.pack (d, t, op, x, y)
    | .contractEnd => [13]
    | .unwindBegin d => 14 :: reg.pack d
    | .unwindEnd r => 15 :: reg.pack r
    | .make d ref fields => 24 :: record.pack (d, ref, fields)
    | .load d p => 34 :: read.pack (d, p)
    | .store p r => 35 :: write.pack (p, r)
    | .drop slot => 36 :: (idOf .slot).pack slot
    | .take d slot => 37 :: take.pack (d, slot)
    | .checkBounds p r => 38 :: write.pack (p, r)
    | .strConst d v => 39 :: (reg ⊗ text).pack (d, v)
    | .strLen d r => 40 :: regs.pack (d, r)
    | .strSlice d r lo hi m => 41 :: slice.pack (d, r, lo, hi, m)
    | .sliceLen d p => 64 :: read.pack (d, p)
    | .call d ref args => 69 :: call.pack (d, ref, args)) fun
    | 0 => arm lit (fun (d, v) => .const d v)
    | 3 => arm regs (fun (d, r) => .copy d r)
    | 5 => arm bin (fun (d, t, op, x, y) => .binary d t op x y)
    | 13 => constant .contractEnd
    | 14 => arm reg .unwindBegin
    | 15 => arm reg .unwindEnd
    | 24 => arm record (fun (d, ref, fields) => .make d ref fields)
    | 34 => arm read (fun (d, p) => .load d p)
    | 35 => arm write (fun (p, r) => .store p r)
    | 36 => arm (idOf .slot) .drop
    | 37 => arm take (fun (d, slot) => .take d slot)
    | 38 => arm write (fun (p, r) => .checkBounds p r)
    | 39 => arm (reg ⊗ text) (fun (d, v) => .strConst d v)
    | 40 => arm regs (fun (d, r) => .strLen d r)
    | 41 => arm slice (fun (d, r, lo, hi, m) => .strSlice d r lo hi m)
    | 64 => arm read (fun (d, p) => .sliceLen d p)
    | 69 => arm call (fun (d, ref, args) => .call d ref args)
    | _ => reject

/-- The executable operation and its ownership witness occupy
separate fields. Neither is reconstructed from the other. -/
structure Instruction where
  /-- Optional ownership action in this instruction. -/
  ownership : Option Effect
  /-- Origin ordinal. -/
  origin : Option (Id .origin)
  /-- Executable payload. -/
  op : Operation
  /-- Start of the source span. -/
  bodyStart : Word
  /-- Length of the source span. -/
  bodyLength : Word
deriving Repr, DecidableEq

/-- Instruction layout common to every block. -/
def instruction : Codec Instruction :=
  (effect.optional ⊗ (idOf .origin).optional ⊗ operation ⊗ word ⊗ word).record
    (fun (e, o, op, s, n) => ⟨e, o, op, s, n⟩)
    (fun i => (i.ownership, i.origin, i.op, i.bodyStart, i.bodyLength))

end Blood.Compiler.BIR.Wire
