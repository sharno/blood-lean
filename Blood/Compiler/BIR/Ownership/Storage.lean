import Blood.Compiler.BIR.Ownership.Countdown
import Blood.Compiler.BIR.Ownership.Declarations

/-! Memory layout for the ownership fragment of linked BIR.
The parameter and local prefix names actual slots. Addressable temporaries
occupy a suffix of the register table. No debug names determine identity. -/

namespace Blood.Compiler.BIR.Ownership

/-- Preserve type identity, including every handle's element index. -/
def valueType (m : Wire.Module) : Wire.Node → Option Ty
  | .record ref => nominal m ref
  | .unit => some .unit
  | .text => some .text
  | .bool => some .bool
  | .scalar .u64 => some (.int false 64)
  | .view elem => some (.view elem.index)
  | .slice elem => some (.slice elem.index)
  | .scalar .u8 | .scalar .u16 | .scalar .u32 | .scalar .i8 | .scalar .i16
  | .scalar .i32 | .scalar .i64 | .scalar .f32 | .scalar .f64 | .scalar .f16
  | .sum .. | .tuple .. | .array .. | .buffer .. | .mutable .. => none

/-- A lending temporary represents a local shared handle. Ordinary
temporaries represent spilled registers, such as a branch result. -/
def named (s : Wire.Slot) : Bool :=
  match s.kind with
  | .paramValue | .paramBorrow | .paramSink | .paramInout | .localVar => true
  | .temp => s.ownership matches .lendingTemp _

/-- The encoded storage partition and its original module. The register limit excludes all spill slots. -/
structure Storage where
  /-- Source of the physical type and field tables. -/
  physical : Wire.Module
  /-- Independently decoded function. -/
  fn : Wire.Function
  /-- Decoded type table, followed by the non-materialized never type. -/
  types : List Ty
  /-- Formal and local slot types. -/
  locals : List Nat
  /-- First reserved spill register. -/
  base : Nat

namespace Storage

/-- Only string destruction needs extra registers. In a module without
a text type there is no way to manufacture the required scratch slot. -/
def scratch (s : Storage) : List Nat :=
  match s.types.idxOf? .text, s.types.idxOf? .unit with
  | some textId, some unitId => [textId, unitId]
  | none, _ | some _, none => []

/-- No lifetime transitions live outside instructions in this fragment. -/
def explicit (f : Wire.Function) : Bool :=
  f.frames.flags.isEmpty && f.frames.pairs.val == 0 && f.frames.tokens.val == 0 &&
  f.frames.blocks.all fun block =>
    block.edges.all List.isEmpty &&
    block.insts.all fun (before, after) => before.isEmpty && after.isEmpty

/-- A shared argument may be a handle, borrowed string storage or a slice.
A whole linear record needs explicit moves even in plain registers. -/
def formal (m : Wire.Module) (types : List Ty) (slots : List Wire.Slot) (i : Nat) (p : Wire.Param) : Bool :=
  p.slot.index == i && slots[i]?.any fun s =>
    s.ty == p.ty && s.ownership == .ordinary && types[p.ty.index]?.any fun ty =>
      match s.kind, p.mode with
      | .paramValue, .read => ty.bits
      | .paramBorrow, .read => ty == .text || (ty matches .view _ | .slice _ | .named ..)
      | .paramSink, .move => ty == .text || ticket m p.ty
      | .paramInout, .inout => ty == .text || (ty matches .named ..)
      | .localVar, _ | .temp, _ | .paramValue, _ | .paramBorrow, _ |
        .paramSink, _ | .paramInout, _ => false

/-- A lending local can keep a handle but cannot become an owning slot. -/
def privateSlot (types : List Ty) (s : Wire.Slot) : Bool :=
  match s.kind, s.ownership with
  | .localVar, .ordinary => true
  | .temp, .lendingTemp _ => (types[s.ty.index]? matches some (.view _))
  | .localVar, _ | .temp, _ | .paramValue, _ | .paramBorrow, _ |
    .paramSink, _ | .paramInout, _ => false

/-- Explicit ownership modes for the supported register types. -/
def register (m : Wire.Module) (types : List Ty) (r : Wire.Id .type) (mode : Wire.RegOwn) : Bool :=
  match mode with
  | .owned => types[r.index]? == some .text
  | .plain => types[r.index]?.any Ty.copyable || ticket m r || (viewRecord m r.index).isSome
  | .borrowed _ => (types[r.index]? matches some .text | some (.view _))
  | .permanent => false

/-- Check both slot boundaries, all spilled types and every storage mode. -/
def read (m : Wire.Module) (f : Wire.Function) : Option Storage := do
  guard (explicit f && Countdown.valid f.code.blocks)
  let types ← m.types.mapM (valueType m)
  -- Appended view nodes can duplicate an earlier type. Their ordinals remain distinct.
  guard (types.filter fun t => !(t matches .view _)).Nodup
  let slots := f.code.slots
  guard (slots.all fun s => !s.guarded)
  guard (Wire.Layout.numbered (formal m types slots) f.code.params)
  let locals := slots.takeWhile named
  guard (f.code.params.length ≤ locals.length)
  guard ((locals.drop f.code.params.length).all (privateSlot types))
  let spills := slots.drop locals.length
  guard (spills.all fun s => s.kind == .temp && s.ownership == .ordinary)
  let regs := f.code.regs
  guard (spills.length ≤ regs.length)
  let base := regs.length - spills.length
  guard (regs.drop base = spills.map Wire.Slot.ty)
  guard (Wire.Layout.aligned (register m types) regs f.frames.regs)
  -- BIR omits the internal never node. No physical index may refer to this suffix.
  return ⟨m, f, types ++ [.never], locals.map (·.ty.index), base⟩

/-- A physical operand cannot read a spill through its reserved register. -/
def reg (s : Storage) (r : Wire.Id .reg) : Option Nat :=
  if r.index < s.base then some r.index else none

/-- Slot numbers from the non-register prefix map directly to locals. -/
def root (s : Storage) (p : Wire.Id .slot) : Option Place :=
  if p.index < s.fn.code.slots.length then
    some (if p.index < s.locals.length then slot p.index
      else temp (s.base + (p.index - s.locals.length)))
  else none

variable {s : Storage} {a b : Wire.Id .slot} {r : Wire.Id .reg} {i j : Nat} {p : Place}

/-- Different encodings cannot alias a direct register. -/
theorem apart (direct : s.reg r = some i) (address : s.root a = some (temp j)) : i < j := by
  simp only [reg] at direct
  split at direct <;> try contradiction
  cases direct
  simp only [root] at address
  split at address <;> try contradiction
  split at address <;> simp [slot, temp] at address
  omega

/-- An addressable place has a unique physical slot number. -/
theorem unique (left : s.root a = some p) (right : s.root b = some p) : a = b := by
  have equal : a.index = b.index := by
    simp only [root] at left right
    split at left <;> try contradiction
    split at right <;> try contradiction
    have same := Option.some.inj (left.trans right.symm)
    split at same <;> split at same <;> simp [slot, temp] at same <;> omega
  cases a; cases b
  exact congrArg Wire.Id.mk (Fin.ext equal)

theorem guarded {m : Wire.Module} {f : Wire.Function}
    (ok : read m f = some s) : Countdown.valid f.code.blocks = true := by
  obtain ⟨_, first, _⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard] at first
  exact first.2

end Storage

private theorem located {ts : List Ty} {ty : Ty} {i : Nat} (ok : ts.idxOf? ty = some i) :
    ts[i]? = some ty := by
  obtain ⟨bound, atIndex, _⟩ := List.idxOf?_eq_some_iff.mp ok
  exact List.getElem?_eq_some_iff.mpr ⟨bound, atIndex⟩

/-- When destructor registers are allocated, both types come from the
module. A missing type cannot be treated as a synthetic ordinal. -/
theorem Storage.scratch_types (s : Storage) :
    s.scratch = [] ∨ ∃ i j, s.scratch = [i,j] ∧
      s.types[i]? = some .text ∧ s.types[j]? = some .unit := by
  unfold scratch
  split
  · next i j ti tj => exact .inr ⟨_, _, rfl, located ti, located tj⟩
  · exact .inl rfl
  · exact .inl rfl

/-- The layout belongs to this exact module and partitions the original
register table at the first spill. -/
theorem Storage.original {m : Wire.Module} {f : Wire.Function} {s : Storage}
    (ok : Storage.read m f = some s) :
    s.fn = f ∧ s.base + (f.code.slots.length - s.locals.length) = f.code.regs.length ∧
    s.physical = m ∧ ∃ ts, m.types.mapM (valueType m) = some ts ∧ s.types = ts ++ [.never] := by
  simp only [Storage.read, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_, _, tys, mapped, _, _, _, _, _, _, _, _, _, _, _, _, _, length, _, _, _, _, rfl⟩ := ok
  simp [guard, List.length_drop] at length
  refine ⟨rfl, ?_, rfl, _, mapped, rfl⟩
  simp only [List.length_drop, List.length_map]
  omega

end Blood.Compiler.BIR.Ownership
