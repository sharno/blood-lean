import Blood.Compiler.Ownership.Check

namespace Blood.Compiler.Ownership
open Cleanup (State Action Schedule step)

variable {b : Body} {s t u : State} {p q : Place} {v : Cell Place}
  {a : Action} {op : Op} {ops : List Op} {blk : Block} {pc i j dst src : Nat}
  {program : List ResourceProc} {d : ResourceProc} {call : Call}
variable {x : Subject} {path : List (Step Unit)} {l : Lender} {result row : Nat}
  {exit : Moves.Exit}
variable {duty : Duties} {prior later : List Op} {mid : State}

/-- The invariant holds at instruction boundaries as well as at block
entries. Owners in a temporary hole have moved to another position
or have already reached the destructor. -/
structure Invariant (b : Body) (s : State) : Prop where
  /-- Every available shared loan has a live source. -/
  safe : Safe b s.store
  /-- Live plus consumed resources, with exact multiplicity. -/
  ledger : b.owners.Perm s.ledger
  /-- No saved depth can be pushed again before restoration. -/
  stack : s.masks.Nodup

theorem Invariant.entry (x : Subject) : Invariant x.body (beginState x) :=
  ⟨initial x.body id, by simp [beginState, Cleanup.State.ledger, start_inventory], .nil⟩

theorem stack_step (stack : s.masks.Nodup) (ran : step a s = some t) : t.masks.Nodup := by
  cases a with
  | ordinary =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact stack
  | push reg =>
    simp only [step] at ran
    split at ran <;> try contradiction
    rename_i fresh
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact List.nodup_cons.mpr ⟨fresh, stack⟩
  | pop dst reg =>
    simp only [step] at ran
    split at ran <;> try contradiction
    rename_i top rest eq
    split at ran <;> try contradiction
    obtain ⟨⟨cell, st⟩, _, more⟩ := Option.bind_eq_some_iff.mp ran
    cases cell <;> try contradiction
    obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp more
    cases result
    rw [eq] at stack
    exact (List.nodup_cons.mp stack).2
  | consume =>
    obtain ⟨_, _, _, _, same⟩ := Cleanup.records ran
    exact same.symm ▸ stack

theorem Invariant.step (inv : Invariant b s) (allowed : permit s a = true)
    (ran : Cleanup.step a s = some t) : Invariant b t :=
  ⟨step_safe inv.safe allowed ran, inv.ledger.trans (Cleanup.step_ledger ran),
    stack_step inv.stack ran⟩

theorem Invariant.run (inv : Invariant b s) (ok : ops.foldlM (examine x) s = some t) :
    Invariant b t := by
  induction ops generalizing s with
  | nil => cases ok; exact inv
  | cons op ops ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_, did, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, allowed, ran⟩ := examined did
    exact ih (inv.step allowed ran) rest

theorem Invariant.once (inv : Invariant b s) (layout : b.layoutOK = true) (token : Place) :
    s.ledger.count token = if token ∈ b.owners then 1 else 0 := by
  have apart := of_decide_eq_true (Bool.and_eq_true_iff.mp layout).1
  have distinct : b.owners.Nodup := (apart.filter _).imp fun rel => rel.1
  exact (inv.ledger.count_eq token).symm.trans distinct.count

theorem Verified.invariant (v : Verified x duty) (ran : At x pc s) : Invariant x.body s := by
  have checked := v.replay ran
  clear ran
  induction checked with
  | entry => exact .entry x
  | follow _ _ done _ ih => exact ih.run (Option.filter_eq_some_iff.mp done).1

/-- Every actual instruction prefix reaches the certified state. -/
theorem Verified.cut (v : Verified x duty) (ran : At x pc s)
    (found : x.body.blocks[pc]? = some blk) (part : blk.ops = prior ++ later)
    (reached : prior.foldlM (advance x) s = some mid) :
    Invariant x.body mid ∧ ∃ out, later.foldlM (examine x) mid = some out ∧
      x.body.termOK blk.term = true ∧ available blk.term out.store = true := by
  obtain ⟨_, out, hit, done⟩ := v.flow.progress (v.replay ran)
  cases hit.symm.trans found
  obtain ⟨accepted, ready⟩ := Option.filter_eq_some_iff.mp done
  rw [part, List.foldlM_append] at accepted
  obtain ⟨_, before, after⟩ := Option.bind_eq_some_iff.mp accepted
  cases (executes_all before).symm.trans reached
  exact ⟨(v.invariant ran).run before, out, after, Bool.and_eq_true_iff.mp ready⟩

/-- Progress and preservation of the raw, unguarded instruction.
The result includes an executable witness for its decoded action. -/
theorem Verified.instruction (v : Verified x duty) (ran : At x pc s)
    (found : x.body.blocks[pc]? = some blk) (part : blk.ops = prior ++ op :: later)
    (reached : prior.foldlM (advance x) s = some mid) :
    Invariant x.body mid ∧ ∃ action next, decode x op = some action ∧
      step action mid = some next ∧ advance x mid op = some next ∧ Invariant x.body next := by
  obtain ⟨inv, _, tail, _⟩ := v.cut ran found part reached
  rw [List.foldlM_cons] at tail
  obtain ⟨_, did, _⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, decoded, allowed, ran⟩ := examined did
  exact ⟨inv, _, _, decoded, ran, executes did, inv.step allowed ran⟩

theorem Verified.after (v : Verified x duty) (ran : At x pc s)
    (found : x.body.blocks[pc]? = some blk)
    (done : finishBlock x (advance x) blk s = some t) :
    Invariant x.body t :=
  (v.invariant ran).run (Option.filter_eq_some_iff.mp (v.accepts ran found done)).1

end Blood.Compiler.Ownership
