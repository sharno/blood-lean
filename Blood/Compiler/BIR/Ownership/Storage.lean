import Blood.Compiler.BIR.Wire.Sound
import Blood.Compiler.Ownership.Replay

/-! Memory layout for the string and shared-handle fragment of linked BIR.
The parameter and local prefix names actual slots. Addressable temporaries
occupy a suffix of the register table. No debug names determine identity. -/

namespace Blood.Compiler.BIR.Ownership

/-- Preserve type identity, including every handle's element index. -/
def valueType : Wire.Node → Option Ty
  | .unit => some .unit
  | .text => some .text
  | .bool => some .bool
  | .scalar .u64 => some (.int false 64)
  | .view elem => some (.view elem.index)
  | .slice elem => some (.slice elem.index)
  | .scalar .u8 | .scalar .u16 | .scalar .u32 | .scalar .i8 | .scalar .i16
  | .scalar .i32 | .scalar .i64 | .scalar .f32 | .scalar .f64 | .scalar .f16
  | .record .. | .sum .. | .tuple .. | .array .. | .buffer .. | .mutable .. => none

/-- A lending temporary represents a local shared handle. Ordinary
temporaries represent spilled registers, such as a branch result. -/
def named (s : Wire.Slot) : Bool :=
  match s.kind with
  | .paramValue | .paramBorrow | .paramSink | .paramInout | .localVar => true
  | .temp => s.ownership matches .lendingTemp _

/-- The encoded storage partition with the two type indices needed
for destructor steps. The register limit excludes all spill slots. -/
structure Storage where
  /-- Independently decoded function. -/
  fn : Wire.Function
  /-- Decoded type table, at the original ordinals. -/
  types : List Ty
  /-- Formal and local slot types. -/
  locals : List Nat
  /-- First reserved spill register. -/
  base : Nat
  /-- String owner type ID. -/
  textId : Nat
  /-- Unit type ID. -/
  unitId : Nat

namespace Storage

/-- No lifetime transitions live outside instructions in this fragment. -/
def explicit (f : Wire.Function) : Bool :=
  f.frames.flags.isEmpty && f.frames.pairs.val == 0 && f.frames.tokens.val == 0 &&
  f.frames.blocks.all fun block =>
    block.edges.all List.isEmpty &&
    block.insts.all fun (before, after) => before.isEmpty && after.isEmpty

/-- A shared argument may be a handle, borrowed string storage or a slice.
Owning arguments and in-out parameters in this fragment are strings. -/
def formal (types : List Ty) (slots : List Wire.Slot) (i : Nat) (p : Wire.Param) : Bool :=
  p.slot.index == i && slots[i]?.any fun s =>
    s.ty == p.ty && s.ownership == .ordinary && types[p.ty.index]?.any fun ty =>
      match s.kind, p.mode with
      | .paramValue, .read => ty.bits
      | .paramBorrow, .read => ty == .text || (ty matches .view _ | .slice _)
      | .paramSink, .move | .paramInout, .inout => ty == .text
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
def register (types : List Ty) (r : Wire.Id .type) (mode : Wire.RegOwn) : Bool :=
  match mode with
  | .owned => types[r.index]? == some .text
  | .plain => types[r.index]?.any Ty.copyable
  | .borrowed _ => (types[r.index]? matches some .text | some (.view _))
  | .permanent => false

/-- Check both slot boundaries, all spilled types and every storage mode. -/
def read (m : Wire.Module) (f : Wire.Function) : Option Storage := do
  guard (explicit f)
  let types ← m.types.mapM valueType
  let some textId := types.idxOf? .text | none
  let some unitId := types.idxOf? .unit | none
  guard types.Nodup
  let slots := f.code.slots
  guard (slots.all fun s => !s.guarded)
  guard (Wire.Layout.numbered (formal types slots) f.code.params)
  let locals := slots.takeWhile named
  guard (f.code.params.length ≤ locals.length)
  guard ((locals.drop f.code.params.length).all (privateSlot types))
  let spills := slots.drop locals.length
  guard (spills.all fun s => s.kind == .temp && s.ownership == .ordinary)
  let regs := f.code.regs
  guard (spills.length ≤ regs.length)
  let base := regs.length - spills.length
  guard (regs.drop base = spills.map Wire.Slot.ty)
  guard (Wire.Layout.aligned (register types) regs f.frames.regs)
  return ⟨f, types, locals.map (·.ty.index), base, textId, unitId⟩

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

end Storage

private theorem located {ts : List Ty} {ty : Ty} {i : Nat} (ok : ts.idxOf? ty = some i) :
    ts[i]? = some ty := by
  obtain ⟨bound, atIndex, _⟩ := List.idxOf?_eq_some_iff.mp ok
  exact List.getElem?_eq_some_iff.mpr ⟨bound, atIndex⟩

/-- The layout is tied to the original function. The scratch registers
begin strictly after every spill and have the types used by release. -/
theorem Storage.original {m : Wire.Module} {f : Wire.Function} {s : Storage}
    (ok : Storage.read m f = some s) :
    s.fn = f ∧ s.base + (f.code.slots.length - s.locals.length) = f.code.regs.length ∧
    s.types[s.textId]? = some .text ∧ s.types[s.unitId]? = some .unit := by
  simp only [Storage.read, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, tys, _, info⟩ := ok
  split at info <;> try contradiction
  rename_i textId text
  split at info <;> try contradiction
  rename_i unitId unit
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at info
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, length, _, _, _, _, rfl⟩ := info
  simp [guard, List.length_drop] at length
  refine ⟨rfl, ?_, located text, located unit⟩
  simp only [List.length_drop, List.length_map]
  omega

end Blood.Compiler.BIR.Ownership
