import Blood.MoveSafety

namespace Blood.Moves

variable {α : Type}

/-- All identities, including those already delivered to consuming sinks. -/
def Frame.inventory (st : Frame α) : List α :=
  st.root.ids ++ st.held.flatMap Tree.ids ++ st.spent

/-- Moving a resource may change its location but never its identity.
The suffix condition prevents a later operation from reclaiming a spent token. -/
structure Preserves (before after : Frame α) : Prop where
  /-- Even temporary holes retain the original layout. -/
  layout : after.root.shape = before.root.shape
  /-- The same resources occur with the same multiplicities. -/
  resources : after.inventory.Perm before.inventory
  /-- Consumption history only grows at the front. -/
  history : before.spent <:+ after.spent

variable {st mid final : Frame α}

/-- No operation has yet transferred ownership. -/
theorem Preserves.refl (s : Frame α) : Preserves s s :=
  ⟨rfl, List.Perm.refl _, List.suffix_refl _⟩

/-- Compose conservation proofs along consecutive steps. -/
theorem Preserves.trans (one : Preserves st mid) (two : Preserves mid final) :
    Preserves st final :=
  ⟨two.layout.trans one.layout, two.resources.trans one.resources, one.history.trans two.history⟩

private theorem here_preserves {a : Access} (ok : here a st = some final) :
    Preserves st final := by
  cases a with
  | read =>
    simp [here] at ok
    exact ok.2 ▸ Preserves.refl st
  | take =>
    simp [here] at ok
    obtain ⟨_, rfl⟩ := ok
    exact ⟨rfl, by simp [Frame.inventory, Tree.ids], List.suffix_refl _⟩
  | fill =>
    obtain ⟨root, held, spent⟩ := st
    cases root <;> cases held <;> simp [here] at ok
    obtain ⟨⟨_, layout⟩, rfl⟩ := ok
    exact ⟨layout, by simp [Frame.inventory, Tree.ids], List.suffix_refl _⟩

private theorem access_preserves {a : Access} {path : Path}
    (ok : access a path st = some final) : Preserves st final := by
  induction path generalizing st final with
  | nil => exact here_preserves ok
  | cons key path ih =>
    obtain ⟨root, held, spent⟩ := st
    cases root with
    | hole | atom => simp [access] at ok
    | pair keys l r =>
      rw [access] at ok
      split at ok
      · obtain ⟨s, step, rfl⟩ := Option.map_eq_some_iff.mp ok
        have h := ih step
        refine ⟨congrArg (fun t => Shape.pair keys t r.shape) h.layout, ?_, h.history⟩
        -- The right sibling sits between the focused subtree and the stack.
        -- Compare multiplicities so its unchanged contribution cancels.
        classical
        apply List.perm_iff_count.mpr
        intro id
        have balanced := h.resources.count_eq id
        simp only [Frame.inventory, Tree.ids, List.count_append] at balanced ⊢
        omega
      split at ok
      · obtain ⟨s, step, rfl⟩ := Option.map_eq_some_iff.mp ok
        have h := ih step
        refine ⟨congrArg (Shape.pair keys l.shape) h.layout, ?_, h.history⟩
        simpa [Frame.inventory, Tree.ids, List.append_assoc] using h.resources.append_left l.ids
      contradiction

/-- Each successful operation conserves ownership, even inside an unfinished move. -/
theorem step_preserves {op : Op} (ok : step op st = some final) : Preserves st final := by
  cases op with
  | atPath => exact access_preserves ok
  | consume =>
    obtain ⟨root, held, spent⟩ := st
    cases held with
    | nil => contradiction
    | cons v rest =>
      simp [step] at ok
      obtain ⟨_, rfl⟩ := ok
      refine ⟨rfl, ?_, List.suffix_append _ _⟩
      have swap : (rest.flatMap Tree.ids ++ v.ids).Perm (v.ids ++ rest.flatMap Tree.ids) :=
        List.perm_append_comm
      simpa [Frame.inventory, List.append_assoc] using (swap.append_right spent).append_left root.ids

/-- Every concrete path preserves ownership, including paths ending in failure. -/
theorem run_preserves {flow : Flow} {choices : Nat → Bool} {tag : Exit}
    (ok : run flow choices st = some (tag, final)) : Preserves st final := by
  induction flow generalizing st choices with
  | exit =>
    simp [run] at ok
    exact ok.2 ▸ Preserves.refl st
  | next op rest ih =>
    obtain ⟨s, step, runRest⟩ := Option.bind_eq_some_iff.mp ok
    exact (step_preserves step).trans (ih runRest)
  | branch l r il ir =>
    rw [run] at ok
    split at ok
    · exact il ok
    · exact ir ok

/-- Discharge the accounting obligations in any restored frame. -/
theorem Preserves.account [DecidableEq α] (kept : Preserves st final)
    (unique : st.inventory.Nodup) (ready : final.ready = true) :
    final.root.full = true ∧ final.held = [] ∧ final.root.shape = st.root.shape ∧
      ∀ id, (final.root.ids ++ final.spent).count id = if id ∈ st.inventory then 1 else 0 := by
  simp only [Frame.ready, Bool.and_eq_true, List.isEmpty_iff] at ready
  refine ⟨ready.1, ready.2, kept.layout, ?_⟩
  intro id
  have counts := (kept.resources.count_eq id).trans unique.count
  simpa only [Frame.inventory, ready.2, List.flatMap_nil, List.append_nil] using counts

/-- For distinct initial identities, every resource occurs exactly once in
the restored input or the sink log. An absent identity cannot appear. -/
theorem linear_exit [DecidableEq α] {flow : Flow} (ok : check flow st.erase = true)
    (unique : st.inventory.Nodup) (choices : Nat → Bool) :
    ∃ tag final, run flow choices st = some (tag, final) ∧
      final.root.full = true ∧ final.held = [] ∧ final.root.shape = st.root.shape ∧
      ∀ id, (final.root.ids ++ final.spent).count id = if id ∈ st.inventory then 1 else 0 := by
  obtain ⟨tag, result, ran, ready⟩ := moves_safe ok choices
  exact ⟨tag, result, ran, (run_preserves ran).account unique ready⟩

end Blood.Moves
