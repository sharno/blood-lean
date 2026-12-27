import Blood.Compiler.Ownership.Progress

namespace Blood.Compiler.Ownership
open Cleanup (State Action Schedule step)

variable {b : Body} {s t u : State} {p q : Place} {v : Cell Place}
  {a : Action} {op : Op} {ops : List Op} {blk : Block} {pc i j dst src : Nat}
  {program : List ResourceProc} {d : ResourceProc} {call : Call}
variable {x : Subject} {path : List (Step Unit)} {l : Lender} {result row : Nat}
  {exit : Moves.Exit}
variable {duty : Duties} {prior later : List Op} {mid : State}

theorem Invariant.distinct (inv : Invariant b s) (layout : b.layoutOK = true) : s.ledger.Nodup :=
  List.nodup_iff_count_eq_ite.mpr fun p => by
    simp only [inv.once layout, inv.ledger.mem_iff]

/-- A recorded consumption cannot coincide with a live owner, even
while control is partway through the cleanup sequence. -/
theorem Invariant.spent (inv : Invariant b s) (layout : b.layoutOK = true)
    (recorded : p ∈ s.history.map Cleanup.Event.input) : p ∉ inventory s.store := by
  intro live
  exact (List.nodup_append.mp (inv.distinct layout)).2.2 p recorded p live rfl

theorem Invariant.unique (inv : Invariant b s) (layout : b.layoutOK = true) :
    (s.history.map Cleanup.Event.input).Nodup :=
  (List.nodup_append.mp (inv.distinct layout)).1

/-- No earlier destructor call can disappear when another action runs. -/
theorem retains (ran : step a s = some t) : s.history <:+ t.history := by
  cases a with
  | ordinary =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact List.suffix_refl _
  | push =>
    simp only [step] at ran
    split at ran <;> try contradiction
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact List.suffix_refl _
  | pop =>
    simp only [step] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    obtain ⟨⟨cell, _⟩, _, more⟩ := Option.bind_eq_some_iff.mp ran
    cases cell <;> try contradiction
    obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp more
    cases result
    exact List.suffix_refl _
  | consume =>
    obtain ⟨_, _, _, added, _⟩ := Cleanup.records ran
    rw [added]
    exact ⟨[_], rfl⟩

/-- Each call uses the real dependency slot and fully consumes a
single-field linear record. It cannot take an absent or already
consumed token, even when the call is reached through a loop. -/
theorem Verified.destructor (v : Verified (.linked program d) duty)
    (ran : At (.linked program d) pc s) (found : d.decl.body.blocks[pc]? = some blk)
    (part : blk.ops = prior ++ .call dst call :: later)
    (reached : prior.foldlM (advance (.linked program d)) s = some mid) :
    ∃ callee ∈ program, d.decl.slots[call.target]? = some callee.decl.row ∧
      callee.record = d.record ∧ call.contract = callee.decl.body.contract ∧
      (callee.decl.body.blocks.flatMap Block.ops).foldlM Cleanup.transfer (.owned (.local 0)) =
        some .spent ∧
      ∃ src token rest next, call.args = [.temp src] ∧
        Store.take (temp src) mid.store = some (.owner token, rest) ∧
        advance (.linked program d) mid (.call dst call) = some next ∧
        next.history = ⟨token, mid.mode⟩ :: mid.history ∧
        token ∉ mid.history.map Cleanup.Event.input ∧ token ∉ inventory next.store := by
  obtain ⟨_, action, next, decoded, did, executed, inv⟩ := v.instruction ran found part reached
  obtain ⟨src, args, allowed, rfl⟩ := call_resolved decoded
  obtain ⟨callee, mem, target, nominal, body, contract⟩ := Cleanup.destination allowed
  obtain ⟨_, _, _, _, destroyed⟩ := Cleanup.consumed body
  obtain ⟨token, rest, take, recorded, _⟩ := Cleanup.records did
  have once := inv.unique v.layout
  rw [recorded, List.map_cons] at once
  exact ⟨callee, mem, target, nominal, contract, destroyed, src, token, rest, next,
    args, take, executed, recorded, (List.nodup_cons.mp once).1,
    inv.spent v.layout (by rw [recorded]; exact List.mem_cons_self ..)⟩

end Blood.Compiler.Ownership
