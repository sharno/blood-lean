import Blood.Compiler.Candidates

/-! Linking direct tail calls. A declaration's type ordinals and slot
numbers are local. Nominal types are compared by their rows in a shared
definition table. A checked plan must reconstruct the complete raw wrapper,
including each read, convention and oracle summary. -/
namespace Blood.Compiler

/-- The portion of the exported signature revalidated here. -/
def Body.contract (b : Body) : Contract := ⟨b.reads, b.changes, b.origins⟩

/-- A common representation for types crossing a call boundary. -/
inductive Interface where
  /-- Empty result. -/
  | unit
  /-- Boolean scalar. -/
  | bool
  /-- Unsigned word. -/
  | word
  /-- String storage. -/
  | text
  /-- Nominal identity in the program's shared definition table. -/
  | nominal (row : Nat)
  /-- A shared handle. -/
  | view (elem : Interface)
  /-- A slice handle. -/
  | slice (elem : Interface)
  /-- A fixed array. -/
  | array (size : Nat) (elem : Interface)
deriving DecidableEq

/-- Resolve type references. Cyclic constructor chains and unresolvable
nominal paths fail instead of equating two unknown types. -/
def Decl.resolve (d : Decl) : Nat → Nat → Option Interface
  | 0, _ => none
  | fuel + 1, id => do
    match ← d.body.types[id]? with
    | .unit => return .unit
    | .bool => return .bool
    | .int false 64 => return .word
    | .text => return .text
    | .named [index] false [] => return .nominal (← d.slots[index]?)
    | .view elem => return .view (← d.resolve fuel elem)
    | .slice elem => return .slice (← d.resolve fuel elem)
    | .array n elem => return .array n (← d.resolve fuel elem)
    | .never | .mut _ | .named .. | .int .. | .closure .. |
      .float _ | .param _ | .tuple _ | .simd .. | .buf _ | .fn .. | .variant .. | .infer _ => none

/-- The public type of a local type index. -/
def Decl.interface (d : Decl) (id : Nat) : Option Interface :=
  d.resolve d.body.types.length id

/-- The public type of an argument or actual place. -/
def Decl.typeAt (d : Decl) (p : Place) : Option Interface :=
  (d.body.typeId p).bind d.interface

/-- An actual is passed by address or copied into an independent scalar
temporary. No copied temporary is allowed to escape as a lender. -/
inductive Passing where
  /-- Shared borrow. -/
  | shared
  /-- Exclusive borrow. -/
  | exclusive
  /-- Copy a scalar. -/
  | scalar
deriving DecidableEq

/-- One argument prepared by the caller. Only paths of direct fields can
be forwarded without saving index values across the call. -/
structure Wire where
  /-- Caller parameter. -/
  input : Nat
  /-- Direct subrecord. -/
  fields : List Nat
  /-- Register used by the acquisition. -/
  register : Nat
  /-- How the call accesses the argument. -/
  passing : Passing
deriving DecidableEq

/-- The source place in the caller. -/
def Wire.place (w : Wire) : Place := ⟨.local w.input, w.fields.map Step.field⟩

/-- The actual acquisition made by a direct wrapper. -/
def Wire.site (w : Wire) : Site :=
  match w.passing with
  | .shared => ⟨w.place, .view, .read⟩
  | .exclusive => ⟨w.place, .mut, .read⟩
  | .scalar => ⟨w.place, .value, .copy⟩

/-- The instruction operand naming the acquisition. -/
def Wire.arg (w : Wire) : Arg :=
  match w.passing with
  | .scalar => .temp w.register
  | .shared | .exclusive => .site w.site

/-- The required callee binder. -/
def Wire.mode (w : Wire) : Binder :=
  match w.passing with
  | .scalar | .shared => .view
  | .exclusive => .mut

/-- Argument passing never elevates shared access to exclusive access. -/
def Wire.allowed (caller : Decl) (w : Wire) : Bool :=
  decide (w.input < caller.body.binders.length) &&
  caller.body.typeOf w.place == caller.body.typeOf (temp w.register) &&
  match w.passing with
  | .exclusive => caller.body.binders[w.input]? == some .mut
  | .shared => true
  | .scalar => (caller.body.typeOf w.place).any Ty.bits

/-- An exclusive actual cannot overlap a second borrowed actual. Scalar
copies are completed before activation. -/
def Compatible (a b : Wire) : Prop :=
  a.passing = .scalar ∨ b.passing = .scalar ∨
  (a.passing = .shared ∧ b.passing = .shared) ∨ Separate a.place b.place

instance (a b : Wire) : Decidable (Compatible a b) := by
  unfold Compatible
  infer_instance

/-- A proposed forwarding wrapper, checked against the entire instruction
stream. A guessed plan has no authority to remove preceding effects. -/
structure Forward where
  /-- Callee slot in the current declaration. -/
  target : Nat
  /-- Actual argument order. -/
  args : List Wire
  /-- The one call result returned unchanged. -/
  result : Nat
deriving DecidableEq

/-- Canonical instruction sequence with the callee's exported contract. -/
def Forward.block (f : Forward) (callee : Decl) : Block :=
  let actual := f.args.map fun w => Op.read w.register w.site
  let call : Call := ⟨f.target, f.args.map Wire.arg, f.args.map Wire.mode, callee.body.contract⟩
  ⟨actual ++ [.call f.result call], .ret f.result⟩

/-- Read a candidate wire from an acquisition. The final comparison with
`Forward.block` checks every unparsed detail as well. -/
private def wireOf : Op → Option Wire
  | .read reg ⟨⟨.local i, steps⟩, how, _⟩ => do
    let fields ← steps.mapM fun s => match s with
      | .field k => some k
      | .index _ | .unionField _ | .payload .. | .deref => none
    let passing ← match how with
      | .view => some Passing.shared
      | .mut => some .exclusive
      | .value => some .scalar
      | .move | .copy => none
    return ⟨i, fields, reg, passing⟩
  | .read .. | .call .. | .fill .. | .make .. | .bind .. | .scopeEnd _ |
    .pure .. | .intrinsic .. | .enter _ | .leave _ | .closure .. | .invoke .. => none

/-- Propose a plan from the raw caller. -/
def Decl.forward (d : Decl) : Option Forward := do
  let [block] := d.body.blocks | none
  let .call result call :: rev := block.ops.reverse | none
  return ⟨call.target, ← rev.reverse.mapM wireOf, result⟩

/-- A successful comparison includes a resolved interface on both sides. -/
def agree (left right : Option Interface) : Bool :=
  left.any (fun t => right == some t)

/-- Match the whole wrapper and check the signature in the correct
environment on each side of the call. -/
def Forward.links (caller callee : Decl) (f : Forward) : Bool :=
  caller.slots[f.target]? == some callee.row &&
  decide (callee.row < caller.row) &&
  caller.body.entry == 0 && caller.body.blocks == [f.block callee] &&
  caller.body.checkEffects &&
  (caller.body.errors.isEmpty && callee.body.errors.isEmpty &&
    caller.body.projections.all caller.body.projectionOK) &&
  caller.body.temps[f.result]? == some caller.body.result &&
  agree (caller.interface caller.body.result) (callee.interface callee.body.result) &&
  f.args.map Wire.mode == callee.body.binders &&
  decide ((f.result :: f.args.map Wire.register).Nodup ∧ f.args.Pairwise Compatible) &&
  f.args.zipIdx.all fun (w, i) =>
    w.allowed caller && agree (caller.typeAt w.place) (callee.typeAt (slot i))

variable {caller callee : Decl} {f : Forward} {w : Wire} {i : Nat}

private theorem agreed {x y : Option Interface} (ok : agree x y = true) :
    ∃ t, x = some t ∧ y = some t := by simpa [agree, Option.any_eq_true] using ok

/-- The slot points to the actual declaration whose full signature is used
at the call. The wrapper has no hidden block and returns the call result. -/
theorem linked_block (ok : f.links caller callee = true) :
    caller.slots[f.target]? = some callee.row ∧ callee.row < caller.row ∧
    caller.body.entry = 0 ∧ caller.body.blocks = [f.block callee] ∧
    caller.body.checkEffects = true := by
  simp only [Forward.links, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨edge, order⟩, entry⟩, blocks⟩, effects⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := ok
  exact ⟨edge, order, entry, blocks, effects⟩

theorem linked_result (ok : f.links caller callee = true) :
    ∃ t, caller.interface caller.body.result = some t ∧ callee.interface callee.body.result = some t := by
  simp only [Forward.links, Bool.and_eq_true] at ok
  exact agreed ok.1.1.1.2

/-- Each actual has the formal's type, and every exclusive argument
comes from a mutable formal of the wrapper itself. -/
theorem linked_argument (ok : f.links caller callee = true) (actual : f.args[i]? = some w) :
    (∃ t, caller.typeAt w.place = some t ∧ callee.typeAt (slot i) = some t) ∧
    w.input < caller.body.binders.length ∧
    (w.passing = .exclusive → caller.body.binders[w.input]? = some .mut) := by
  have valid := (Bool.and_eq_true_iff.mp ok).2
  have h := List.all_eq_true.mp valid (w, i) (List.mem_zipIdx_iff_getElem?.mpr actual)
  obtain ⟨allowed, types⟩ := Bool.and_eq_true_iff.mp h
  simp only [Wire.allowed, Bool.and_eq_true, decide_eq_true_eq] at allowed
  refine ⟨agreed types, allowed.1.1, ?_⟩
  intro write
  simpa [write] using allowed.2

theorem linked_disjoint (ok : f.links caller callee = true) :
    f.args.Pairwise Compatible := by
  simp only [Forward.links, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.1.2.2

end Blood.Compiler
