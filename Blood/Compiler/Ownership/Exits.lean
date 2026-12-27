import Blood.Compiler.Ownership.Consumption

namespace Blood.Compiler.Ownership
open Cleanup (State Action Schedule step)

variable {b : Body} {s t u : State} {p q : Place} {v : Cell Place}
  {a : Action} {op : Op} {ops : List Op} {blk : Block} {pc i j dst src : Nat}
  {program : List ResourceProc} {d : ResourceProc} {call : Call}
variable {x : Subject} {path : List (Step Unit)} {l : Lender} {result row : Nat}
  {exit : Moves.Exit}
variable {duty : Duties} {prior later : List Op} {mid : State}

/-- The same structured-exit guarantee applies after moves, loans,
ordinary calls and masked cleanup, on either path out of the frame. -/
structure Discharged (x : Subject) (duty : Duties) (term : Term)
    (result : Nat) (exit : Moves.Exit) (s : State) : Prop where
  /-- The register is the operand of a real return or raise. -/
  sent : Cleanup.Sends term result exit
  /-- No unwinding mask survives the call. -/
  unmasked : s.masks = []
  /-- Direct events followed by enabled actions in reverse registration order. -/
  order : s.history.reverse = duty.events exit
  /-- Every borrowed argument is restored, including writable ones. -/
  restored : x.body.restored s.store = true
  /-- No owner is left in the disappearing part of the frame. -/
  accounted : x.body.accounted result s.store = true
  /-- Actual loans are still valid, even those retained in packages. -/
  safe : Safe x.body s.store
  /-- The result specifically accounts for the claims in the contract. -/
  accepted : output x.body term s = true
  /-- Any promised transfer goes through the outgoing register itself. -/
  payload : duty.payload exit result s = true
  /-- Exactly one destination per owner, including the retained arguments. -/
  once : ∀ p, (s.history.map Cleanup.Event.input ++ deliveredIds x.body result s.store).count p =
    if p ∈ x.body.owners then 1 else 0

theorem Verified.discharged (v : Verified x duty)
    (ran : At x pc s) (found : x.body.blocks[pc]? = some blk)
    (done : finishBlock x (advance x) blk s = some t)
    (sent : Cleanup.Sends blk.term result exit) :
    Discharged x duty blk.term result exit t := by
  have guard := v.post ran found done
  have inv := v.after ran found done
  have checked : t.masks = [] ∧ t.history.reverse = duty.events exit ∧
      x.body.restored t.store = true ∧ x.body.accounted result t.store = true ∧
      output x.body blk.term t = true ∧ duty.payload exit result t = true := by
    generalize blk.term = term at sent guard ⊢
    cases sent <;> simp only [discharge, List.isEmpty_iff, Bool.and_eq_true, beq_iff_eq] at guard
    all_goals
      obtain ⟨⟨⟨⟨⟨mask, order⟩, restored⟩, accounted⟩, valid⟩, payload⟩ := guard
      exact ⟨mask, order, restored, accounted, valid, payload⟩
  obtain ⟨mask, order, restored, accounted, valid, payload⟩ := checked
  refine ⟨sent, mask, order, restored, accounted, inv.safe, valid, payload, ?_⟩
  intro token
  rw [delivered_inventory accounted]
  exact inv.once v.layout token

/-- A still-live owner must occupy one of the exact outgoing slots. -/
theorem Discharged.placed {term : Term} {token : Place}
    (ok : Discharged x duty term result exit s)
    (owner : (p, Cell.owner token) ∈ s.store) : p = temp result ∨ p ∈ x.body.retained := by
  simpa [Cell.free] using List.all_eq_true.mp ok.accounted _ owner

/-- A moved-in local and its fields cannot remain owners when the
frame is released. This includes declared failures. -/
theorem Discharged.released {term : Term} (ok : Discharged x duty term result exit s)
    (formal : p.root = .local i) (moved : x.body.binders[i]? = some .move) (token : Place) :
    (p, Cell.owner token) ∉ s.store := by
  intro owner
  rcases ok.placed owner with reg | kept
  · simp [reg, temp] at formal
  · simp [Body.retained, formal, moved] at kept

/-- The returned loan's storage survives and the actual source belongs
to the result-origin summary of this body. -/
theorem Discharged.view (ok : Discharged x duty (.ret result) result .success s)
    {elem : Nat} (ty : x.body.types[x.body.result]? = some (.view elem)) :
    ∃ lender, Store.fetch (temp result) s.store = some (.loan lender) ∧
      Backed x.body s.store lender ∧ Survives x.body s.store lender ∧ Declared x.body [] lender := by
  obtain ⟨lender, actual, live, claim⟩ := Ownership.view ok.accepted ty
  exact ⟨lender, actual, (ok.safe.fetch actual).source, live, claim⟩

theorem Discharged.component (ok : Discharged x duty (.ret result) result .success s)
    {shape : Shape} {sources : List Lender}
    (packed : Store.fetch (temp result) s.store = some (.package shape sources))
    (member : sources[i]? = some l) :
    Backed x.body s.store l ∧ Survives x.body s.store l ∧
      Declared x.body (shape.output i) l :=
  ⟨ok.safe.fetch packed l (List.mem_of_getElem? member), Ownership.component ok.accepted packed member⟩

theorem Discharged.delivers {spec : Schedule} {term : Term}
    (ok : Discharged x (.scheduled spec) term result exit s) :
    ∃ value, Store.fetch (temp result) s.store = some value ∧ value.ids = spec.delivered exit := by
  simpa only [Duties.payload, Option.any_eq_true, beq_iff_eq] using ok.payload

/-- The failure row is one-based, identifies a nominal type and
carries an owned or empty payload. No loan escapes in that payload. -/
theorem Verified.failure (v : Verified x duty)
    (ran : At x pc s) (found : x.body.blocks[pc]? = some blk)
    (done : finishBlock x (advance x) blk s = some t)
    (raised : blk.term = .raise row result) :
    Discharged x duty (.raise row result) result .failure t ∧
      (∃ n path, row = n + 1 ∧ x.body.errors[n]? = some path ∧
        x.body.typeOf (temp result) = some (.named path false [])) ∧
      ∃ value, Store.fetch (temp result) t.store = some value ∧ ErrorPayload value := by
  have sent : Cleanup.Sends blk.term result .failure := raised ▸ .failure row result
  have ok := v.discharged ran found done sent
  rw [raised] at ok
  refine ⟨ok, ?_, output_failure ok.accepted⟩
  have typed := (Bool.and_eq_true_iff.mp (Option.filter_eq_some_iff.mp done).2).1
  cases row with
  | zero => simp [raised, Body.termOK, Body.errorType] at typed
  | succ n =>
    simp [raised, Body.termOK, Body.errorType, Option.any_eq_true] at typed
    obtain ⟨_, ⟨path, declared, rfl⟩, val⟩ := typed
    exact ⟨n, path, rfl, declared, val⟩

theorem Verified.returned (v : Verified x duty)
    (ran : At x pc s) (found : x.body.blocks[pc]? = some blk)
    (done : finishBlock x (advance x) blk s = some t) (returned : blk.term = .ret result) :
    Discharged x duty (.ret result) result .success t ∧
      x.body.temps[result]? = some x.body.result ∧ x.body.result < x.body.types.length := by
  have sent : Cleanup.Sends blk.term result .success := returned ▸ .success result
  have ok := v.discharged ran found done sent
  rw [returned] at ok
  have typed := (Bool.and_eq_true_iff.mp (Option.filter_eq_some_iff.mp done).2).1
  exact ⟨ok, by simpa [returned, Body.termOK] using typed, v.declared⟩

end Blood.Compiler.Ownership
