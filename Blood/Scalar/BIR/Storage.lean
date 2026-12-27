import Blood.Scalar.BIR.Program

namespace Blood.Scalar.BIR
open Compiler Compiler.BIR

/-- Keep the order and exact row numbers of all supported types. -/
def decodeType : Wire.Node → Option Ty
  | .unit => some .unit
  | .bool => some .bool
  | .scalar .u64 => some (.int false 64)
  | .slice e => some (.slice e.index)
  | .scalar .u8 | .scalar .u16 | .scalar .u32 | .scalar .i8 | .scalar .i16
  | .scalar .i32 | .scalar .i64 | .scalar .f32 | .scalar .f64 | .scalar .f16
  | .record .. | .sum .. | .tuple .. | .array .. | .text | .buffer .. | .view ..
  | .mutable .. => none

/-- Storage names for decoding a solved body. Register operands can
only name the prefix. The suffix is reserved for addressable slots. -/
structure Storage where
  /-- All admitted types. -/
  types : List Ty
  /-- Formal slots in signature order. -/
  params : List Formal
  /-- Physical register types. -/
  regs : List (Wire.Id .type)
  /-- First ordinal reserved for a spilled temporary. -/
  base : Nat

/-- A scalar parameter names its own slot. An indexed load also needs
the exact element type from the module row. -/
def formal (types : List Ty) (slots : List Wire.Slot)
    (pair : Wire.Param × Nat) : Option Formal := do
  let (p, pos) := pair
  let s ← slots[pos]?
  guard (p.slot.index = pos ∧ p.mode = .read ∧ s.ty = p.ty)
  match s.kind with
  | .paramValue =>
    guard (types[p.ty.index]? = some (.int false 64))
    return .word p.ty
  | .paramBorrow =>
    let .slice i ← types[p.ty.index]? | none
    guard (types[i]? = some (.int false 64))
    if h : i < 2^32 then return .slice p.ty ⟨⟨i, h⟩⟩ else none
  | .paramInout | .paramSink | .localVar | .temp => none

/-- Only plain values with no ghost actions need to be interpreted
here. Borrowed slice arguments may have a loan domain, but no generated
loan transitions are silently dropped. -/
def plain (f : Wire.Function) : Bool :=
  let empty := fun (v : Wire.Flags) => !v.zero && !v.borrowed
  f.frames.pairs == 0 && f.frames.tokens == 0 && f.frames.flags.isEmpty &&
  f.code.slots.all (fun s => s.ownership == .ordinary && !s.guarded) &&
  f.frames.regs.all (· == .plain) && f.counted.slots.all empty && f.counted.regs.all empty &&
  f.frames.blocks.all fun b =>
    b.edges.all List.isEmpty && b.insts.all fun (before, after) => before.isEmpty && after.isEmpty

namespace Storage

/-- Only accept the spill convention when the types and all direct
register uses admit the partition. No hint is read from debug names. -/
def read (m : Wire.Module) (f : Wire.Function) : Option Storage := do
  guard (plain f)
  let types ← m.types.mapM decodeType
  guard (types[f.code.result.index]? = some (.int false 64))
  let params ← f.code.params.zipIdx.mapM (formal types f.code.slots)
  let spills := f.code.slots.drop params.length
  let regs := f.code.regs
  guard (spills.length ≤ regs.length)
  let base := regs.length - spills.length
  guard (spills.all (fun s => s.kind == .temp && types[s.ty.index]? == some (.int false 64)))
  guard (regs.drop base = spills.map Wire.Slot.ty)
  return ⟨types, params, regs, base⟩

/-- A register of the required type outside the temporary slot domain. -/
def reg (s : Storage) (r : Wire.Id .reg) (ty : Ty) : Option Nat := do
  guard (r.index < s.base)
  let idx ← s.regs[r.index]?
  guard (s.types[idx.index]? = some ty)
  return r.index

/-- All numeric registers in this fragment are unsigned words. -/
def word (s : Storage) (r : Wire.Id .reg) := s.reg r (.int false 64)

/-- Slot zero after the formals maps to the first reserved register. -/
def spill (s : Storage) (slot : Wire.Id .slot) : Option Nat := do
  guard (s.params.length ≤ slot.index)
  let idx := s.base + (slot.index - s.params.length)
  guard (idx < s.regs.length)
  return idx

variable {s : Storage} {r : Wire.Id .reg} {a b : Wire.Id .slot} {i j : Nat} {ty : Ty}

/-- An encoded register cannot alias any addressable temporary. -/
theorem apart (direct : s.reg r ty = some i) (indirect : s.spill a = some j) : i < j := by
  simp [reg, spill, guard, Option.bind_eq_some_iff] at direct indirect
  omega

/-- Two different slot addresses cannot be collapsed to one temporary. -/
theorem unique (left : s.spill a = some i) (right : s.spill b = some i) : a = b := by
  simp [spill, guard, Option.bind_eq_some_iff] at left right
  have h : a.index = b.index := by omega
  cases a; cases b
  exact congrArg Wire.Id.mk (Fin.ext h)

end Storage
end Blood.Scalar.BIR
