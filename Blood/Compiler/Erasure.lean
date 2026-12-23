import Blood.Compiler.Store

/-! The ownership pass can erase resource identities. Successful operations
and missing transitions agree in both directions. -/
namespace Blood.Compiler

variable {α : Type}

/-- Erase the identity of an owner, without changing its ownership status. -/
def Cell.erase : Cell α → Cell Unit
  | .bits => .bits
  | .owner _ => .owner ()
  | .loan l => .loan l
  | .package shape sources => .package shape sources
  | .hole => .hole

/-- Abstract slots, retaining loan sources and the locations of holes. -/
def Store.erase (s : Store α) : Store Unit := s.map fun (p, v) => (p, v.erase)

@[simp] theorem Cell.free_erase (v : Cell α) : v.erase.free = v.free := by cases v <;> rfl

@[simp] theorem Cell.present_erase (v : Cell α) : v.erase.present = v.present := by cases v <;> rfl

@[simp] private theorem erase_cons (p : Place) (v : Cell α) (s : Store α) :
    Store.erase ((p, v) :: s) = (p, v.erase) :: Store.erase s := rfl

@[simp] private theorem erase_revoke (f : Place → Bool) (v : Cell α) :
    (v.revoke f).erase = v.erase.revoke f := by
  cases v with
  | bits | hole | owner => rfl
  | «package» shape sources =>
    by_cases h : sources.any (Lender.affected f) <;> simp [Cell.revoke, Cell.erase, h]
  | loan l =>
    cases l with
    | held => rfl
    | storage p => by_cases h : f p <;> simp [Cell.revoke, Cell.erase, h]

@[simp] private theorem revoke_erase (f : Place → Bool) (s : Store α) :
    Store.revoke f (Store.erase s) = Store.erase (Store.revoke f s) := by
  simp [Store.revoke, Store.erase, Function.comp_def]

/-- Erasure of a value and its continuation store. -/
def erasePair (x : Cell α × Store α) : Cell Unit × Store Unit :=
  (x.1.erase, Store.erase x.2)

private theorem exchange_erase (p : Place) (v : Cell α) (s : Store α) :
    Store.exchange p v.erase (Store.erase s) = (Store.exchange p v s).map erasePair := by
  induction s with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨q, old⟩ := entry
    simp only [erase_cons, Store.exchange]
    split
    · rfl
    · rw [ih, Option.map_map, Option.map_map]
      rfl

private theorem take_erase (p : Place) (s : Store α) :
    Store.take p (Store.erase s) = (Store.take p s).map erasePair := by
  unfold Store.take
  rw [show (Cell.hole : Cell Unit) = (Cell.hole : Cell α).erase from rfl, exchange_erase]
  cases Store.exchange p .hole s with
  | none => rfl
  | some pair =>
    obtain ⟨v, tail⟩ := pair
    simp [erasePair]

private theorem put_erase (p : Place) (v : Cell α) (s : Store α) :
    Store.put p v.erase (Store.erase s) = (Store.put p v s).map Store.erase := by
  unfold Store.put
  rw [exchange_erase]
  cases Store.exchange p v s with
  | none => rfl
  | some pair => obtain ⟨old, tail⟩ := pair; simp [erasePair]

private theorem move_erase (src dst : Place) (s : Store α) :
    Store.move src dst (Store.erase s) = (Store.move src dst s).map Store.erase := by
  unfold Store.move
  rw [take_erase]
  cases Store.take src s with
  | none => rfl
  | some pair => exact put_erase dst pair.1 pair.2

/-- An erased environment has exactly the same bindings. -/
theorem lookup_erase (p : Place) (s : Store α) :
    (Store.erase s).lookup p = (s.lookup p).map Cell.erase := by
  induction s with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨q, old⟩ := entry
    simp only [erase_cons, List.lookup_cons]
    split <;> simp [ih]

/-- The shape checker cannot supply an operand when the runtime slot is empty. -/
theorem fetch_erase (p : Place) (s : Store α) :
    Store.fetch p (Store.erase s) = (Store.fetch p s).map Cell.erase := by
  unfold Store.fetch
  rw [lookup_erase]
  cases s.lookup p <;> simp [Option.filter, apply_ite]

private theorem put_bits (p : Place) (s : Store α) :
    Store.put p .bits (Store.erase s) = (Store.put p .bits s).map Store.erase :=
  put_erase p .bits s

private theorem put_loan (p : Place) (l : Lender) (s : Store α) :
    Store.put p (.loan l) (Store.erase s) = (Store.put p (.loan l) s).map Store.erase :=
  put_erase p (.loan l) s

private theorem put_package (p : Place) (shape : Shape) (sources : List Lender) (s : Store α) :
    Store.put p (.package shape sources) (Store.erase s) =
      (Store.put p (.package shape sources) s).map Store.erase :=
  put_erase p (.package shape sources) s

private theorem read_erase (site : Site) (dst : Place) (s : Store α) :
    Store.read site dst (Store.erase s) = (Store.read site dst s).map Store.erase := by
  unfold Store.read
  cases site.release with
  | take => exact move_erase _ _ _
  | dropAfter => rfl
  | read | copy =>
    rw [fetch_erase]
    cases Store.fetch site.place s with
    | none => rfl
    | some v => cases v <;> simp [Cell.erase, put_bits, put_loan, put_package]

private theorem scope_erase (ids : List Nat) (s : Store α) :
    Store.scopeEnd ids (Store.erase s) = (Store.scopeEnd ids s).map Store.erase := by
  induction s with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨p, v⟩ := entry
    simp only [erase_cons, Store.scopeEnd, ih]
    cases Store.scopeEnd ids rest with
    | none => rfl
    | some tail =>
      simp only [Option.map_some, Cell.free_erase]
      split
      · split <;> rfl
      · simp

@[simp] private theorem bits_erase (s : Store α) (i : Nat) :
    Store.bits (Store.erase s) i = Store.bits s i := by
  unfold Store.bits
  rw [fetch_erase]
  cases Store.fetch (temp i) s with
  | none => rfl
  | some v => cases v <;> rfl

private theorem compute_erase (s : Store α) (op : Scalar) (args : List Arg) :
    Store.compute (Store.erase s) op args = Store.compute s op args := by
  unfold Store.compute
  split <;> simp

private theorem primitive_erase (s : Store α) (op : Intrinsic) (args : List Arg) :
    Store.primitive (Store.erase s) op args = (Store.primitive s op args).map Cell.erase := by
  unfold Store.primitive
  split
  · simp only [fetch_erase, Option.map_map]
    rfl
  · rename_i t
    rw [fetch_erase]
    cases Store.fetch (temp t) s with
    | none => rfl
    | some v => cases v <;> rfl
  · rename_i t lo hi
    simp only [bits_erase, fetch_erase]
    split
    · cases Store.fetch (temp t) s with
      | none => rfl
      | some v => cases v <;> rfl
    · rfl
  all_goals rfl

private theorem gather_erase (s : Store α) (parts : List Nat) :
    Store.gather (Store.erase s) parts = Store.gather s parts := by
  unfold Store.gather
  congr 1
  funext i
  rw [fetch_erase]
  cases Store.fetch (temp i) s with
  | none => rfl
  | some v => cases v <;> rfl

private theorem transfer_erase (op : Op) (s : Store α) :
    transfer op (Store.erase s) = (transfer op s).map Store.erase := by
  cases op with
  | read => exact read_erase _ _ _
  | fill => exact move_erase _ _ _
  | make dst shape parts =>
    simp only [transfer, gather_erase]
    cases Store.gather s parts with
    | none => rfl
    | some sources => exact put_package _ _ _ _
  | scopeEnd => exact scope_erase _ _
  | pure =>
    simp only [transfer, compute_erase]
    split
    · exact put_bits _ _
    · rfl
  | intrinsic dst kind args =>
    simp only [transfer, primitive_erase]
    cases Store.primitive s kind args with
    | none => rfl
    | some v => exact put_erase _ v _
  | call | bind | enter | leave | closure | invoke => rfl

/-- A raw operation is stuck exactly when its erased execution is stuck. -/
theorem execute_erase (op : Op) (s : Store α) :
    execute op (Store.erase s) = (execute op s).map Store.erase := by
  have same : Store.bits (Store.erase s) = Store.bits s := funext (bits_erase s)
  simp only [execute, same, transfer_erase]
  split <;> rfl

/-- Erasure respects the order in which operands become available. -/
theorem sequence_erase (ops : List Op) (s : Store α) :
    sequence ops (Store.erase s) = (sequence ops s).map Store.erase := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [sequence, List.foldlM_cons, execute_erase]
    cases execute op s with
    | none => rfl
    | some t => exact ih t

@[simp] theorem available_erase (term : Term) (s : Store α) :
    available term (Store.erase s) = available term s := by
  cases term <;> simp [available, fetch_erase]

/-- The entire block, including its terminator operand, reflects success
and failure exactly. -/
theorem runBlock_erase (block : Block) (s : Store α) :
    runBlock block (Store.erase s) = (runBlock block s).map Store.erase := by
  simp only [runBlock, sequence_erase]
  cases sequence block.ops s <;> simp [Option.filter, apply_ite]

end Blood.Compiler
