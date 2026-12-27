import Blood.Compiler.BIR.Ownership.Bounds

namespace Blood.Compiler.BIR.Ownership

/-- Each physical instruction contributes one ownership transition.
Replacement consumes the old value before moving in the new one. -/
inductive Action where
  /-- One ordinary operation in the ownership machine. -/
  | run (op : Op)
  /-- A replacing store to an occupied string slot. -/
  | replace (target : Place) (src : Nat)
  /-- Destruction of the string at an occupied slot. -/
  | drop (target : Place)
deriving DecidableEq

namespace Storage

/-- Encoded register type and ownership mode, by physical register ID. -/
def typeOf (s : Storage) (r : Wire.Id .reg) : Option Ty := do
  let ty ← s.fn.code.regs[r.index]?
  s.types[ty.index]?

/-- Raw loads may not reclassify a loan as an owning register. -/
def mode (s : Storage) (r : Wire.Id .reg) := s.fn.frames.regs[r.index]?

/-- Read a word or a handle through a checked dynamic subscript.
The element index comes from the slice table and must agree with the
operand. A proved subscript requires additional evidence elsewhere. -/
def address (s : Storage) (p : Wire.Place) : Option Place := do
  let base ← s.root p.root
  match p.steps with
  | [] => return base
  | [.index i elem .checked] =>
    let .local n := base.root | none
    let parent ← s.locals[n]?
    guard (s.types[parent]? = some (.slice elem.index))
    guard (s.typeOf i = some (.int false 64))
    return ⟨base.root, [.index (← s.reg i)]⟩
  | _ => none

/-- A raw read only creates a loan from string storage. Copying forwards
an existing handle or a bit value. Access through a separate loan proof
is outside this fragment. -/
def load (s : Storage) (dst : Wire.Id .reg) (p : Wire.Place) (e : Option Wire.Effect) :
    Option Action := do
  let d ← s.reg dst
  let loc ← s.address p
  match e with
  | some (.copy _ (.root _)) =>
    guard (s.mode dst = some .plain)
    return .run (.read d ⟨loc, .value, .copy⟩)
  | some (.read _ (.root _) loan) =>
    guard (s.typeOf dst = some .text ∧ s.mode dst = some (.borrowed loan))
    return .run (.read d ⟨loc, .value, .read⟩)
  | _ => none

/-- A moved string needs an owned register. Taking a handle out of a
spill just transfers the handle. -/
def movable (s : Storage) (r : Wire.Id .reg) : Bool :=
  s.mode r == some .owned || s.mode r == some .plain

/-- Stores without a solved transfer may only write copyable values.
The consuming forms require an owned string from a direct register. -/
def write (s : Storage) (p : Wire.Place) (src : Wire.Id .reg) (e : Option Wire.Effect) :
    Option Action := do
  guard p.steps.isEmpty
  let target ← s.root p.root
  let r ← s.reg src
  match e with
  | none =>
    guard ((s.typeOf src).any Ty.copyable)
    return .run (.fill target r)
  | some (.fill (.root _) (.consume _)) =>
    guard (s.mode src = some .owned)
    return .run (.fill target r)
  | some (.replace (.root _) (.consume _)) =>
    guard (s.mode src = some .owned)
    return .replace target r
  | _ => none

/-- Literal types are checked before erasing a unit or word to bits. -/
def constant (s : Storage) (dst : Wire.Id .reg) (v : Wire.Literal) : Option Action := do
  let d ← s.reg dst
  match v with
  | .unit =>
    guard (s.typeOf dst = some .unit)
    return .run (.pure d (.bits 0) [] .checked)
  | .scalar .u64 value =>
    guard (s.typeOf dst = some (.int false 64))
    return .run (.pure d (.bits value.val) [] .checked)
  | .bool _ | .scalar _ _ => none

/-- A slice can carry the same loan ID or be represented as a plain
copyable handle. Its actual lender is always taken from the live store. -/
def sliceMode (s : Storage) (dst src : Wire.Id .reg) : Bool :=
  s.mode dst == some .plain ||
    ((s.mode dst matches some (.borrowed _)) && s.mode dst == s.mode src)

/-- Decode the executable operands. Cross-table validation independently
requires every attached effect to name those exact operands. -/
def instruction (s : Storage) (seen : List Wire.Operation) (i : Wire.Instruction) :
    Option Action := do
  match i.op with
  | .const d v =>
    guard i.ownership.isNone
    s.constant d v
  | .load dst p => s.load dst p i.ownership
  | .take dst id =>
    guard (i.ownership matches some (.take _ (.root _)))
    guard (s.movable dst)
    return .run (.read (← s.reg dst) ⟨← s.root id, .move, .take⟩)
  | .store p src => s.write p src i.ownership
  | .drop id =>
    let some (.drop (.root p) none none) := i.ownership | none
    guard p.steps.isEmpty
    return .drop (← s.root id)
  | .strLen dst src =>
    guard i.ownership.isNone
    return .run (.intrinsic (← s.reg dst) .len [.temp (← s.reg src)])
  | .strSlice dst src lo hi test =>
    guard (i.ownership.isNone && s.sliceMode dst src && Bounds.allowed seen src lo hi test)
    return .run (.intrinsic (← s.reg dst) .slice
      [.temp (← s.reg src), .temp (← s.reg lo), .temp (← s.reg hi)])
  | .copy .. | .binary .. | .contractEnd | .unwindBegin .. | .unwindEnd .. |
    .make .. | .checkBounds .. | .strConst .. | .sliceLen .. | .call .. => none

/-- Do not assume a test was performed when it was actually omitted. -/
theorem bounds {s : Storage} {seen : List Wire.Operation} {i : Wire.Instruction}
    {a : Action} {dst src lo hi : Wire.Id .reg}
    (ok : s.instruction seen i = some a) (slice : i.op = .strSlice dst src lo hi .proved) :
    Bounds.allowed seen src lo hi .proved = true := by
  simp only [instruction, slice] at ok
  obtain ⟨_, permit, _⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard] at permit
  exact permit.2.2

/-- Control transfers preserve the exact target numbers. No implicit
handler, alternate entry or fall-through edge is inserted. -/
def terminator (s : Storage) : Wire.Terminator → Option Term
  | .jump j => some (.jump j.index)
  | .branch r yes no _ => do return .branch (← s.reg r) yes.index no.index
  | .ret r _ => do
    guard (s.typeOf r != some .text || s.mode r == some .owned)
    return .ret (← s.reg r)
  | .switch .. | .trap .. | .interrupt .. => none

end Storage

end Blood.Compiler.BIR.Ownership
