import Blood.Compiler.Resources

/-! Structured exits. A normal result and an explicitly raised error both
send a value to the caller. The two cases differ in the type of that value
and in whether the result can contain a loan. -/
namespace Blood.Compiler

/-- A raised payload in this fragment is owned or is a freshly constructed
empty error record. Neither can hold a reference to a discarded frame. -/
inductive ErrorPayload {α : Type} : Cell α → Prop where
  /-- An input resource transferred as the error. -/
  | moved (id : α) : ErrorPayload (.owner id)
  /-- A nullary error record. -/
  | empty (id : Nat) : ErrorPayload (.package (.record id []) [])

variable {b : Body} {α : Type} {labels : Place → α} {i t row : Nat}
  {block : Block} {s out : Store α}

private theorem payload {v : Cell α} (accepted : v.erase.errorOK = true) :
    ErrorPayload v := by
  cases v with
  | owner id => exact .moved id
  | bits | hole | loan => contradiction
  | «package» shape parts =>
    cases shape with
    | array => contradiction
    | record n fields =>
      cases fields <;> cases parts <;> first | contradiction | exact .empty n

/-- A failing exit cannot leak a reference to a discarded frame. -/
theorem output_failure {check : List (Step Unit) → Lender → Bool}
    (ok : b.outputWith check (.raise row t) (Store.erase out) = true) :
    ∃ value, Store.fetch (temp t) out = some value ∧ ErrorPayload value := by
  simp only [Body.outputWith, fetch_erase] at ok
  cases got : Store.fetch (temp t) out with
  | none => simp [got] at ok
  | some val =>
    rw [got] at ok
    exact ⟨val, rfl, payload ok⟩

/-- Every actual raise uses a declared error row, supplies a matching
non-borrowing payload, restores the retained arguments, and accounts for
all identities across the failure boundary. -/
theorem Verified.failure (v : Verified b)
    (ran : Arrives b runBlock (b.start labels) i s)
    (found : b.blocks[i]? = some block) (step : runBlock block s = some out)
    (raised : block.term = .raise row t) :
    (∃ n path, row = n + 1 ∧ b.errors[n]? = some path ∧
      b.typeOf (temp t) = some (.named path false [])) ∧
    (∃ value, Store.fetch (temp t) out = some value ∧ ErrorPayload value) ∧
    b.restored out = true ∧ (deliveredIds b t out).Perm (inventory (b.start labels)) := by
  refine ⟨typed_raise v.typed found raised, ?_, v.clean_raise ran found step raised,
    v.linear ran found step (.inr ⟨row, raised⟩)⟩
  have ok := (v.checked_post ran found step).1
  rw [raised, Body.outputOK] at ok
  exact output_failure ok

/-- A resource left in any slot other than a retained argument or the
outgoing register would be abandoned. No such owner is reachable. -/
theorem Verified.no_abandoned_owner (v : Verified b)
    (ran : Arrives b runBlock (b.start labels) i s)
    (found : b.blocks[i]? = some block) (step : runBlock block s = some out)
    (sent : Sends block.term t) {p : Place} {id : α} (owner : (p, Cell.owner id) ∈ out) :
    p = temp t ∨ p ∈ b.retained := by
  have checked := List.all_eq_true.mp (v.accounted ran found step sent) _ owner
  simpa [Cell.free] using checked

/-- In particular, a parameter consumed by the call cannot remain the
owner of anything when its frame is popped. -/
theorem Verified.move_discharged (v : Verified b)
    (ran : Arrives b runBlock (b.start labels) i s)
    (found : b.blocks[i]? = some block) (step : runBlock block s = some out)
    (sent : Sends block.term t) {p : Place} {k : Nat} (input : p.root = .local k)
    (moved : b.binders[k]? = some .move) (id : α) : (p, Cell.owner id) ∉ out := by
  intro owner
  rcases v.no_abandoned_owner ran found step sent owner with same | retained
  · simp [same, temp] at input
  · simp [Body.retained, input, moved] at retained

/-- A still-live loan to storage can never refer to a moved formal at
the return boundary. A forwarded handle instead names its own lender. -/
theorem Survives.not_moved {p : Place} {k : Nat} (alive : Survives b out (.storage p))
    (input : p.root = .local k) : b.binders[k]? ≠ some .move := by
  cases alive with
  | storage member _ =>
    simp [Body.retained, input] at member
    exact member.2

end Blood.Compiler
