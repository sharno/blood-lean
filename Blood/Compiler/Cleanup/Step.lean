import Blood.Compiler.Cleanup.Consumer
import Blood.Compiler.Flow

/-! Ownership transfer across explicit and deferred destructor calls.
Resource identities are their distinct original input places. The machine
keeps the list of saved mask registers and the order of actual calls. -/
namespace Blood.Compiler.Cleanup

/-- Distinguish a direct consumption from a masked cleanup action. -/
inductive Mode where
  /-- Ordinary invocation. -/
  | direct
  /-- At least one unwind mask is active. -/
  | masked
deriving DecidableEq

/-- Transfer of a particular ownership right to a destructor. -/
structure Event where
  /-- Original identity, retained through moves and other transfers. -/
  input : Place
  /-- Execution context of the invocation. -/
  mode : Mode
deriving DecidableEq

/-- The linear state at block boundaries and between instructions. -/
structure State where
  /-- Contents of locals and temporaries. -/
  store : Store Place
  /-- The top of the stack is the next mask to restore. -/
  masks : List Nat
  /-- Recorded in reverse order, one event per successful consumption. -/
  history : List Event
deriving DecidableEq

/-- Empty local mask stack, with the caller's original resource identities. -/
def initial (d : ResourceProc) : State := ⟨d.decl.body.start id, [], []⟩

/-- Operations at this boundary, after resolving the destructor's contract. -/
inductive Action where
  /-- An ordinary operation from the ownership machine. -/
  | ordinary (op : Op)
  /-- Save the depth before entering a cleanup region. -/
  | push (reg : Nat)
  /-- Restore the most recently saved depth. -/
  | pop (dst reg : Nat)
  /-- Pass the record to its destructor and receive unit. -/
  | consume (dst src : Nat)
deriving DecidableEq

/-- Only unwind intrinsics can touch the signed mask registers. The other
instructions run through the ordinary operand checks. -/
def decode (program : List ResourceProc) (d : ResourceProc) (op : Op) : Option Action :=
  let b := d.decl.body
  match op with
  | .intrinsic dst .unwindBegin [] =>
    if b.typeOf (temp dst) == some (.int true 32) then some (.push dst) else none
  | .intrinsic dst .unwindEnd [.temp src] =>
    if b.typeOf (temp dst) == some .unit && b.typeOf (temp src) == some (.int true 32)
    then some (.pop dst src) else none
  | .call dst call =>
    match call.args with
    | [.temp src] => if consumes program d dst call src then some (.consume dst src) else none
    | _ => none
  | .read dst _ =>
    if b.opOK op && b.typeOf (temp dst) != some (.int true 32) then some (.ordinary op) else none
  | .fill _ src =>
    if b.opOK op && b.typeOf (temp src) != some (.int true 32) then some (.ordinary op) else none
  | .pure .. | .scopeEnd _ | .make .. => if b.opOK op then some (.ordinary op) else none
  | .enter _ | .leave _ | .bind .. | .closure .. | .invoke .. | .intrinsic .. => none

/-- Record the mode at the point of transfer. -/
def State.mode (s : State) : Mode := if s.masks.isEmpty then .direct else .masked

/-- Operational semantics independent of the source-level expected order.
A popped register must be the most recent saved value. -/
def step (a : Action) (s : State) : Option State :=
  match a with
  | .ordinary op => (execute op s.store).map fun st => {s with store := st}
  | .push reg =>
    if reg ∈ s.masks then none
    else (Store.put (temp reg) .bits s.store).map fun st => {s with store := st, masks := reg :: s.masks}
  | .pop dst reg => do
    let head :: tail := s.masks | none
    if head ≠ reg then none else
      let (.bits, rest) ← Store.take (temp reg) s.store | none
      let st ← Store.put (temp dst) .bits rest
      return {s with store := st, masks := tail}
  | .consume dst src => do
    let (.owner token, rest) ← Store.take (temp src) s.store | none
    let st ← Store.put (temp dst) .bits rest
    return {s with store := st, history := ⟨token, s.mode⟩ :: s.history}

/-- Run all the operations in evaluation order. -/
def run (program : List ResourceProc) (d : ResourceProc) (ops : List Op) (s : State) :
    Option State :=
  ops.foldlM (fun st op => (decode program d op).bind fun a => step a st) s

/-- Execute a raw block, including the operand of its terminator. -/
def block (program : List ResourceProc) (d : ResourceProc) (blk : Block) (s : State) :
    Option State :=
  (run program d blk.ops s).filter fun out =>
    d.decl.body.termOK blk.term && available blk.term out.store

/-- A relation defined without the source-level specification. -/
abbrev At (program : List ResourceProc) (d : ResourceProc) :=
  Arrives d.decl.body (block program d) (initial d)

/-- All rights are either live or already delivered to a destructor. -/
def State.ledger (s : State) : List Place := s.history.map Event.input ++ inventory s.store

variable {s out : State} {program : List ResourceProc} {d : ResourceProc} {a : Action}

private theorem kept {before after : Store Place} {v : Cell Place} {src dst : Nat}
    (took : Store.take (temp src) before = some (v, after))
    {final : Store Place} (put : Store.put (temp dst) .bits after = some final) :
    (inventory before).Perm (v.ids ++ inventory final) :=
  (take_balance took).resources.trans (List.Perm.append_left _ (put_free rfl put).resources)

/-- This invariant holds independently of the checker and schedule,
including for graph prefixes that will never return. -/
theorem step_ledger (ok : step a s = some out) : s.ledger.Perm out.ledger := by
  cases a with
  | ordinary op =>
    obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact List.Perm.append_left _ (execute_conserves ran).resources
  | push reg =>
    simp only [step] at ok
    split at ok <;> try contradiction
    obtain ⟨_, put, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact List.Perm.append_left _ (put_free rfl put).resources
  | pop dst reg =>
    simp only [step] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    obtain ⟨⟨v, rest⟩, took, more⟩ := Option.bind_eq_some_iff.mp ok
    cases v <;> try contradiction
    obtain ⟨st, put, result⟩ := Option.bind_eq_some_iff.mp more
    cases result
    exact List.Perm.append_left _ (kept took put)
  | consume dst src =>
    obtain ⟨⟨v, rest⟩, took, more⟩ := Option.bind_eq_some_iff.mp ok
    cases v <;> try contradiction
    obtain ⟨st, put, result⟩ := Option.bind_eq_some_iff.mp more
    cases result
    have h := kept took put
    apply List.perm_iff_count.mpr
    intro token
    have eq := h.count_eq token
    simp only [State.ledger, Cell.ids, List.map_cons, List.count_append, List.count_cons,
      List.count_nil] at eq ⊢
    omega

theorem run_ledger {ops : List Op} (ran : run program d ops s = some out) :
    s.ledger.Perm out.ledger := by
  induction ops generalizing s with
  | nil =>
    cases ran
    exact .refl _
  | cons op ops ih =>
    rw [run, List.foldlM_cons] at ran
    obtain ⟨mid, did, tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, moved⟩ := Option.bind_eq_some_iff.mp did
    exact (step_ledger moved).trans (ih tail)

theorem block_ledger {blk : Block} (ok : block program d blk s = some out) :
    s.ledger.Perm out.ledger :=
  run_ledger (Option.filter_eq_some_iff.mp ok).1

/-- Each actual destructor step consumes one live input and records
the mask context observed at the call. -/
theorem records {dst src : Nat} (ok : step (.consume dst src) s = some out) :
    ∃ token rest, Store.take (temp src) s.store = some (.owner token, rest) ∧
      out.history = ⟨token, s.mode⟩ :: s.history ∧ out.masks = s.masks := by
  obtain ⟨⟨v, rest⟩, took, more⟩ := Option.bind_eq_some_iff.mp ok
  cases v <;> try contradiction
  obtain ⟨st, _, result⟩ := Option.bind_eq_some_iff.mp more
  cases result
  exact ⟨_, _, took, rfl, rfl⟩

/-- Reaching a block cannot mint or lose a right to consume an input. -/
theorem arrivals_ledger {pc : Nat} (ran : At program d pc s) :
    d.decl.body.owners.Perm s.ledger := by
  induction ran with
  | entry => simp [initial, State.ledger, start_inventory]
  | follow _ _ done _ ih => exact ih.trans (block_ledger done)

end Blood.Compiler.Cleanup
