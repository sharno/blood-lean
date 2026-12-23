import Blood.Moves

namespace Blood.Moves

variable {α : Type}

/-- Abstract storage retains the exact boundary of each vacant subtree. -/
def Tree.erase : Tree α → Tree Unit
  | .hole expected => .hole expected
  | .atom _ => .atom ()
  | .pair keys l r => .pair keys l.erase r.erase

/-- Forget identities but preserve occupancy and the number of consumptions. -/
def Frame.erase (st : Frame α) : Frame Unit :=
  ⟨st.root.erase, st.held.map Tree.erase, st.spent.map (fun _ => ())⟩

@[simp] private theorem full_erase (t : Tree α) : t.erase.full = t.full := by
  induction t <;> simp_all [Tree.erase, Tree.full]

@[simp] private theorem shape_erase (t : Tree α) : t.erase.shape = t.shape := by
  induction t <;> simp_all [Tree.erase, Tree.shape]

@[simp] private theorem ids_erase (t : Tree α) :
    t.erase.ids = t.ids.map (fun _ => ()) := by
  induction t <;> simp_all [Tree.erase, Tree.ids]

private theorem here_erase (a : Access) (st : Frame α) :
    here a st.erase = (here a st).map Frame.erase := by
  obtain ⟨root, held, spent⟩ := st
  cases a with
  | read | take => simp [here, Frame.erase, apply_ite, Tree.erase]
  | fill =>
    cases root <;> cases held <;> simp [here, Frame.erase, Tree.erase, apply_ite]

private theorem access_erase (a : Access) (path : Path) (st : Frame α) :
    access a path st.erase = (access a path st).map Frame.erase := by
  induction path generalizing st with
  | nil => exact here_erase a st
  | cons key path ih =>
    obtain ⟨root, held, spent⟩ := st
    cases root with
    | hole | atom => rfl
    | pair keys l r =>
      have left := ih ⟨l, held, spent⟩
      have right := ih ⟨r, held, spent⟩
      simp only [Frame.erase, Tree.erase] at left right ⊢
      rw [access, access]
      split
      · rw [left, Option.map_map, Option.map_map]; rfl
      split
      · rw [right, Option.map_map, Option.map_map]; rfl
      · rfl

/-- Erasure commutes with execution, including getting stuck. -/
theorem step_erase (op : Op) (st : Frame α) :
    step op st.erase = (step op st).map Frame.erase := by
  cases op with
  | atPath a path => exact access_erase a path st
  | consume =>
    obtain ⟨root, held, spent⟩ := st
    cases held <;> simp [Frame.erase, step, apply_ite]

/-- Erasure cannot hide pending exit obligations. -/
@[simp] theorem Frame.ready_erase (st : Frame α) : st.erase.ready = st.ready := by
  simp [Frame.erase, Frame.ready]

/-- Every choice sequence in checked code executes without an invalid access,
restores the mutable input to full occupancy and leaves no outstanding owners. -/
theorem moves_safe {flow : Flow} {st : Frame α} (ok : check flow st.erase = true)
    (choices : Nat → Bool) :
    ∃ tag final, run flow choices st = some (tag, final) ∧ final.ready = true := by
  induction flow generalizing st choices with
  | exit tag =>
    exact ⟨tag, st, rfl, by simpa [check, Frame.ready, Frame.erase] using ok⟩
  | next op rest ih =>
    rw [check, step_erase] at ok
    cases h : step op st with
    | none => simp [h] at ok
    | some mid =>
      simp [h] at ok
      simpa [run, h] using ih ok choices
  | branch l r il ir =>
    simp only [check, Bool.and_eq_true] at ok
    rw [run]
    split
    · exact il ok.1 _
    · exact ir ok.2 _

end Blood.Moves
