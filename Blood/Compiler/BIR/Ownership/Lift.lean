import Blood.Compiler.BIR.Arithmetic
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
  /-- End the lifetime of a private shared handle. -/
  | expire (localId : Nat)
deriving DecidableEq

namespace Storage

/-- Encoded register type and ownership mode, by physical register ID. -/
def typeOf (s : Storage) (r : Wire.Id .reg) : Option Ty := do
  let ty ← s.fn.code.regs[r.index]?
  s.types[ty.index]?

/-- Raw loads may not reclassify a loan as an owning register. -/
def mode (s : Storage) (r : Wire.Id .reg) := s.fn.frames.regs[r.index]?

/-- Stores and whole-place extractions are restricted to a slot or a
direct field. The operand carries the field type redundantly. Require
it to match the child at that ordinal in the nominal declaration. -/
def destination (s : Storage) (p : Wire.Place) : Option Place := do
  let base ← s.root p.root
  match p.steps with
  | [] => return base
  | [.field k child] =>
    let parent ← s.locals[p.root.index]?
    guard ((fields s.physical).contains ⟨parent, .field k.val, child.index⟩)
    return ⟨.local p.root.index, [.field k.val]⟩
  | _ => none

/-- Read a word or a handle through a checked dynamic subscript.
The element index comes from the slice table and must agree with the
operand. A proved subscript requires additional evidence elsewhere. -/
def address (s : Storage) (p : Wire.Place) : Option Place := do
  match p.steps with
  | [.index i elem .checked] =>
    let parent ← s.locals[p.root.index]?
    guard (s.types[parent]? = some (.slice elem.index))
    guard (s.typeOf i = some (.int false 64))
    return ⟨.local p.root.index, [.index (← s.reg i)]⟩
  | [.field k child] =>
    if s.physical.types[child.index]? matches some (.view _) then
      let parent ← s.locals[p.root.index]?
      let row ← declaration s.physical parent
      let field ← row.fields[k.val]?
      guard (viewField s.physical field child)
      return ⟨.local p.root.index, [.field k.val]⟩
    else s.destination p
  | _ => s.destination p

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
  | some (.take _ (.root _)) =>
    guard (s.mode dst = some .owned)
    return .run (.read d ⟨loc, .move, .take⟩)
  | some (.read _ (.root _) loan) =>
    guard (s.typeOf dst = some .text ∧ s.mode dst = some (.borrowed loan))
    return .run (.read d ⟨loc, .value, .read⟩)
  | _ => none

/-- A moved string needs an owned register. Taking a handle out of a
spill just transfers the handle. -/
def movable (s : Storage) (r : Wire.Id .reg) : Bool :=
  s.mode r == some .owned || s.mode r == some .plain

/-- The linker emits bare stores for both scalars and linear structs
without runtime reference counts. Both move the source in this machine.
Replacing an occupied owner requires an explicit ownership instruction. -/
def write (s : Storage) (p : Wire.Place) (src : Wire.Id .reg) (e : Option Wire.Effect) :
    Option Action := do
  let target ← s.destination p
  let r ← s.reg src
  match e with
  | none =>
    guard ((s.typeOf src).any Ty.copyable || s.fn.code.regs[r]?.any fun ty =>
      ticket s.physical ty || (viewRecord s.physical ty.index).isSome)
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

/-- The constructor cites a declaration reference independently of its
destination register. Match both, then check each physical operand
against its declaration field in order. -/
def pack (s : Storage) (dst : Wire.Id .reg) (ref : Wire.Id .reference)
    (args : List (Wire.Id .reg)) : Option Op := do
  let out ← s.reg dst
  let parent ← s.fn.code.regs[dst.index]?
  let row ← viewRecord s.physical parent.index
  guard (row.ref = ref ∧ s.mode dst = some .plain)
  let regs ← args.mapM s.reg
  let types ← args.mapM fun r => s.fn.code.regs[r.index]?
  guard (Wire.Layout.aligned (viewField s.physical) row.fields types)
  return .make out (.record parent.index (types.map Wire.Id.index)) regs

/-- Only a private handle slot can expire. Formal slots and register
spills are outside this operation's domain. -/
def localView (s : Storage) (id : Wire.Id .slot) : Bool :=
  s.fn.code.params.length ≤ id.index && (s.locals[id.index]?.bind (s.types[·]?) matches some (.view _))

/-- Decode the executable operands. Cross-table validation independently
requires every attached effect to name those exact operands. -/
def instruction (s : Storage) (seen : List Wire.Operation) (i : Wire.Instruction) :
    Option Action := do
  match i.op with
  | .const d v =>
    guard i.ownership.isNone
    s.constant d v
  | .binary dst ty op x y =>
    guard (i.ownership.isNone && s.types[ty.index]? == some (.int false 64))
    let policy := match s.fn.header.overflow with
      | none | some .trap => Overflow.checked
      | some .wrap => Overflow.wrap
    let arith ← wordOp policy op
    return .run (.pure (← s.reg dst) (.binary arith.op)
      [.temp (← s.reg x), .temp (← s.reg y)] arith.mode)
  | .load dst p => s.load dst p i.ownership
  | .take dst id =>
    guard (i.ownership matches some (.take _ (.root _)))
    guard (s.movable dst)
    return .run (.read (← s.reg dst) ⟨← s.root id, .move, .take⟩)
  | .store p src => s.write p src i.ownership
  | .drop id =>
    let some (.drop (.root p) none none) := i.ownership | none
    guard p.steps.isEmpty
    if s.localView id then return .expire id.index
    return .drop (← s.root id)
  | .strLen dst src =>
    guard i.ownership.isNone
    return .run (.intrinsic (← s.reg dst) .len [.temp (← s.reg src)])
  | .strSlice dst src lo hi test =>
    guard (i.ownership.isNone && s.sliceMode dst src && Bounds.allowed seen src lo hi test)
    return .run (.intrinsic (← s.reg dst) .slice
      [.temp (← s.reg src), .temp (← s.reg lo), .temp (← s.reg hi)])
  | .make dst ref parts =>
    guard i.ownership.isNone
    return .run (← s.pack dst ref parts)
  | .copy .. | .contractEnd | .unwindBegin .. | .unwindEnd .. |
    .checkBounds .. | .strConst .. | .sliceLen .. | .call .. => none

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
    guard ((s.typeOf r != some .text || s.mode r == some .owned) &&
      s.fn.code.regs[r.index]? == some s.fn.code.result &&
      ((viewRecord s.physical s.fn.code.result.index).isNone || s.mode r == some .plain))
    return .ret (← s.reg r)
  | .switch .. | .trap .. | .interrupt .. => none

end Storage

end Blood.Compiler.BIR.Ownership
