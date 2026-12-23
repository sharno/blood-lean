import Blood.Compiler.Region.Erase
import Blood.Compiler.Typing

/-! Region-sensitive instruction semantics. This pass follows the lifetime
of a slice. Bounds, arithmetic and allocation failure can stop the program
earlier and are outside the lifetime projection. -/
namespace Blood.Compiler.Region

/-- Instructions with all implicit lifetime operands made explicit. -/
inductive Action where
  /-- Begin an arena provider. -/
  | enter (i : Nat)
  /-- End the innermost provider. -/
  | leave (i : Nat)
  /-- Allocate in the innermost provider. -/
  | alloc (dst len init : Nat)
  /-- Load one scalar from a live slice. -/
  | get (dst : Nat) (fromSlot : Root) (index : Nat)
  /-- Produce a scalar after reading registers. -/
  | scalar (dst : Nat) (args : List Nat)
  /-- Transfer a slot and invalidate the old binding. -/
  | move (src dst : Root)
  /-- Copy an initialized scalar. -/
  | copy (src dst : Root)
  /-- End local bindings. -/
  | clear (ids : List Nat)
deriving DecidableEq

/-- Only the operations represented by the lifetime projection are accepted.
A literal and a binary operation must still pass the ordinary typing pass. -/
def decode : Op → Option Action
  | .enter i => some (.enter i)
  | .leave i => some (.leave i)
  | .intrinsic dst .regionSlice [.temp n, .temp init] => some (.alloc dst n init)
  | .pure dst (.bits _) [] _ => some (.scalar dst [])
  | .pure dst (.binary _) [.temp a, .temp b] _ => some (.scalar dst [a, b])
  | .read dst ⟨⟨r, [.index i]⟩, _, .copy⟩ => some (.get dst r i)
  | .read dst ⟨⟨r, []⟩, _, .copy⟩ => some (.copy r (.temp dst))
  | .read dst ⟨⟨r, []⟩, _, .take⟩ => some (.move r (.temp dst))
  | .fill ⟨r, []⟩ src => some (.move (.temp src) r)
  | .scopeEnd ids => some (.clear ids)
  | .call .. | .bind .. | .closure .. | .invoke .. | .make .. | .intrinsic .. | .pure .. | .read .. | .fill .. => none

variable {α : Type} [DecidableEq α]

/-- Test availability of a scalar operand. -/
def State.bits (s : State α) (r : Root) : Bool :=
  decide (s.read r = some .bits)

/-- A usable slice must have a current ticket. -/
def State.slice (s : State α) (r : Root) : Bool :=
  match s.read r with
  | some (.slice ..) => true
  | none | some .bits | some .vacant => false

/-- Read all scalar arguments before committing the destination. -/
def State.inputs (s : State α) (args : List Nat) : Bool :=
  args.all fun t => s.bits (.temp t)

/-- Accessing a revoked handle, missing an operand or popping out of
order is stuck. Deallocation in the concrete machine preserves stale slots. -/
def step (p : Policy α) (a : Action) (s : State α) : Option (State α) :=
  match a with
  | .enter i => s.enter p i
  | .leave i => s.leave p i
  | .clear ids => some (s.clear ids)
  | .scalar dst args => if s.inputs args then some (s.put (.temp dst) .bits) else none
  | .copy src dst => if s.bits src then some (s.put dst .bits) else none
  | .get dst r i =>
    if s.bits (.temp i) && s.slice r then some (s.put (.temp dst) .bits) else none
  | .move src dst => (s.read src).map fun v => (s.put src .vacant).put dst v
  | .alloc dst len init =>
    match s.stack with
    | [] => none
    | (i,t) :: _ =>
      if s.inputs [len, init] then some (s.put (.temp dst) (.slice i t)) else none

/-- Each instruction has to decode before it is executed. -/
def run (p : Policy α) (ops : List Op) (s : State α) : Option (State α) :=
  ops.foldlM (fun st op => (decode op).bind fun a => step p a st) s

/-- Branch and return operands must be initialized scalars. -/
def available (term : Term) (s : State α) : Bool :=
  match term with
  | .ret t | .branch t .. => s.bits (.temp t)
  | .jump _ | .trap => true
  | .unreachable | .raise .. => false

/-- Instructions followed by a transfer. -/
def block (p : Policy α) (blk : Block) (s : State α) : Option (State α) :=
  (run p blk.ops s).filter (available blk.term)

/-- A normal return cannot transfer any live arena to the caller. -/
def closed (s : State α) : Bool := s.stack.isEmpty

variable (s : State Ticket)

theorem erase_bits (r : Root) : s.erase.bits r = s.bits r := by
  simp only [State.bits, erase_read]
  cases s.read r with
  | none => rfl
  | some v => cases v <;> rfl

theorem erase_slice (r : Root) : s.erase.slice r = s.slice r := by
  simp only [State.slice, erase_read]
  cases s.read r with
  | none => rfl
  | some v => cases v <;> rfl

theorem erase_inputs (args : List Nat) : s.erase.inputs args = s.inputs args := by
  simp only [State.inputs, erase_bits]

theorem erase_step (a : Action) :
    step checker a s.erase = (step runtime a s).map State.erase := by
  cases a with
  | enter i => exact erase_enter s i
  | leave i => exact erase_leave s i
  | clear ids => exact congrArg some (erase_clear s ids).symm
  | scalar | copy | get =>
    simp only [step]
    first | rw [erase_inputs] | rw [erase_bits, erase_slice] | rw [erase_bits]
    split
    · simp only [Option.map_some, erase_put]
      rfl
    · rfl
  | move src dst =>
    simp only [step, erase_read]
    cases h : s.read src with
    | none => rfl
    | some v =>
      simp only [Option.map_some, erase_put, show (s.put src .vacant).stack = s.stack from rfl,
        erased_live s h]
      rfl
  | alloc dst len init =>
    simp only [step, erase_inputs]
    obtain ⟨stack, slots⟩ := s
    cases stack with
    | nil => rfl
    | cons hd tail =>
      obtain ⟨i,t⟩ := hd
      simp only [State.erase, List.map_cons]
      split
      · simp [State.put, State.erase, Cell.erase, Cell.live, Cell.hide, List.filter_map,
          Function.comp_def]
      · rfl

theorem erase_run (ops : List Op) :
    run checker ops s.erase = (run runtime ops s).map State.erase := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [run, List.foldlM_cons, Option.bind_eq_bind] at ih ⊢
    cases decode op with
    | none => rfl
    | some a =>
      simp only [Option.bind_some, erase_step]
      cases step runtime a s with
      | none => rfl
      | some mid => exact ih mid

theorem erasure :
    Graph.Erasure (block runtime) (block checker) closed closed State.erase where
  op blk st := by
    simp only [block, erase_run]
    cases run runtime blk.ops st with
    | none => rfl
    | some out =>
      cases blk.term <;> simp [Option.filter, available, erase_bits] <;> split <;> simp_all
  exit st := by simp [closed, State.erase]

end Blood.Compiler.Region
