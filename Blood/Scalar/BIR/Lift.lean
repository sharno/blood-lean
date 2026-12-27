import Blood.Scalar.BIR.Storage

namespace Blood.Scalar.BIR
open Compiler Compiler.BIR

/-- A binary instruction retains both its word policy and the status
of a possible runtime check. -/
structure Arithmetic where
  /-- Underlying scalar operation. -/
  op : Binary
  /-- Checked or modular. -/
  mode : Overflow
  /-- Residual obligation on the path to this instruction. -/
  guard : Guard
deriving DecidableEq

/-- No-wrap, in-range and nonzero variants must establish definedness
at their own program point. In particular a wrap cannot be used to
justify a no-wrap instruction. -/
def arithmetic (mode : Mode) : Wire.Binary → Option Arithmetic
  | .addChecked => some ⟨.add, .checked, .runtime⟩
  | .subChecked => some ⟨.sub, .checked, .runtime⟩
  | .mulChecked => some ⟨.mul, .checked, .runtime⟩
  | .divChecked => some ⟨.div, .checked, .runtime⟩
  | .remChecked => some ⟨.rem, .checked, .runtime⟩
  | .shlChecked => some ⟨.shl, .checked, .runtime⟩
  | .shrChecked => some ⟨.shr, .checked, .runtime⟩
  | .addNoWrap => some ⟨.add, .checked, .required⟩
  | .subNoWrap => some ⟨.sub, .checked, .required⟩
  | .mulNoWrap => some ⟨.mul, .checked, .required⟩
  | .divNonZero => some ⟨.div, .checked, .required⟩
  | .remNonZero => some ⟨.rem, .checked, .required⟩
  | .shlInRange => some ⟨.shl, .checked, .required⟩
  | .shrInRange => some ⟨.shr, .checked, .required⟩
  | .addWrap => some ⟨.add, .wrap, .runtime⟩
  | .subWrap => some ⟨.sub, .wrap, .runtime⟩
  | .mulWrap => some ⟨.mul, .wrap, .runtime⟩
  | .shlWrap => some ⟨.shl, .wrap, .runtime⟩
  | .shrWrap => some ⟨.shr, .wrap, .runtime⟩
  | .bitAnd => some ⟨.bitAnd, mode.code, .runtime⟩
  | .bitOr => some ⟨.bitOr, mode.code, .runtime⟩
  | .bitXor => some ⟨.bitXor, mode.code, .runtime⟩
  | .gt => some ⟨.gt, mode.code, .runtime⟩
  | .eq | .ne | .lt | .le | .ge | .mulHigh | .rotateRight | .rotateLeft |
    .floatAdd | .floatSub | .floatMul | .floatDiv | .floatRem | .clmul => none

namespace Storage

/-- Read an immutable argument, or a single well-typed element of it. -/
def load (s : Storage) (dst : Wire.Id .reg) (p : Wire.Place) : Option Inst := do
  let d ← s.word dst
  let arg ← s.params[p.root.index]?
  match arg with
  | .word _ =>
    guard p.steps.isEmpty
    return ⟨.read d ⟨slot p.root.index, .value, .copy⟩, .runtime⟩
  | .slice _ elem =>
    let [.index idx ty policy] := p.steps | none
    guard (elem = ty)
    let i ← s.word idx
    let place := Compiler.Place.mk (.local p.root.index) [.index i]
    let read := Op.read d ⟨place, .value, .copy⟩
    match policy with
    | .checked => return ⟨read, .runtime⟩
    | .proved => return ⟨read, .required⟩
    | .indexMax _ => none

/-- Agreement of the ordinary operation with the attached witness has
already been checked. Here we restrict which transfers the scalar
machine can faithfully execute. -/
def instruction (s : Storage) (mode : Mode) (i : Wire.Instruction) : Option Inst := do
  match i.op with
  | .const dst lit =>
    guard i.ownership.isNone
    let .scalar .u64 n := lit | none
    return ⟨.pure (← s.word dst) (.bits n.val) [] mode.code, .runtime⟩
  | .binary dst ty op x y =>
    guard i.ownership.isNone
    guard (s.types[ty.index]? = some (.int false 64))
    let a ← arithmetic mode op
    let d ← s.reg dst (if a.op == .gt then .bool else .int false 64)
    let l ← s.word x
    let r ← s.word y
    return ⟨.pure d (.binary a.op) [.temp l, .temp r] a.mode, a.guard⟩
  | .load dst p =>
    guard (i.ownership matches some (.copy _ (.root _)))
    s.load dst p
  | .store p src =>
    guard (p.steps.isEmpty && i.ownership.isNone)
    return ⟨.fill (temp (← s.spill p.root)) (← s.word src), .runtime⟩
  | .take dst slotId =>
    guard (i.ownership matches some (.take _ (.root _)))
    return ⟨.read (← s.word dst) ⟨temp (← s.spill slotId), .move, .take⟩, .runtime⟩
  | .copy .. | .contractEnd | .unwindBegin .. | .unwindEnd .. | .make .. | .drop ..
  | .checkBounds .. | .strConst .. | .strLen .. | .strSlice .. | .sliceLen .. | .call .. => none

/-- Only plain returns and branches have a scalar source counterpart. -/
def transfer (s : Storage) : Wire.Terminator → Option Term
  | .jump j => some (.jump j.index)
  | .branch c a b _ => do return .branch (← s.reg c .bool) a.index b.index
  | .ret r _ => do return .ret (← s.word r)
  | .switch .. | .interrupt .. | .trap .. => none

/-- Translate in evaluation order, retaining all blocks. -/
def block (s : Storage) (mode : Mode) (b : Wire.Block) : Option Block := do
  return ⟨← b.insts.mapM (s.instruction mode), ← s.transfer b.term⟩

end Storage

/-- A closed, single-definition library. The sole public symbol is
looked up by reference in the decoded envelope. -/
def lift {bytes : Wire.Bytes} (c : Wire.Checked .library bytes) : Option Program := do
  let m := c.program
  let [f] := m.functions | none
  let [(ref, name)] := m.names | none
  guard (ref = m.entry ∧ f.header.ref = ref ∧ m.target = "x86_64-unknown-linux-gnu")
  let s ← Storage.read m f
  let mode := match f.header.overflow with
    | none | some .trap => Mode.checked
    | some .wrap => Mode.wrap
  return ⟨name, mode, s.types, s.params, s.regs, f.code.result,
    ← f.code.blocks.mapM (s.block mode)⟩

/-- Decode and lift a complete library. -/
def read (bytes : Wire.Bytes) : Option Program := (Wire.check .library bytes).bind lift

/-- Physical instructions are only obtained from an exact byte
parse accompanied by checked frame evidence. -/
theorem from_bytes {bytes : Wire.Bytes} {p : Program} (ok : read bytes = some p) :
    ∃ c : Wire.Checked .library bytes, lift c = some p ∧
      bytes = (Wire.envelope .library).pack c.program := by
  obtain ⟨c, _, lifted⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨c, lifted, (Wire.exact_bytes c.parsed).2⟩

end Blood.Scalar.BIR
