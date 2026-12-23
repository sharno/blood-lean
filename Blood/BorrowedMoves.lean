import Blood.Lifetime
import Blood.Linearity

namespace Blood.Moves

/-- Interpret a resource tree as the caller storage of the view model.
A moved subtree is absent, including when it is the entire mutable root. -/
def Tree.snapshot : Tree Nat → Option Value
  | .hole _ => none
  | .atom id => some (.scalar id)
  | .pair keys l r => some (.record fun f =>
      if f = keys.left then l.snapshot else if f = keys.right then r.snapshot else none)

/-- Reading through a missing root or field yields no value. -/
def Tree.observe (t : Tree Nat) (path : Path) : Option Value :=
  t.snapshot.bind (·.read path)

/-- Taking a field invalidates a borrow even if the same value is put back later. -/
def Op.targets : Op → List Path
  | .atPath .read _ | .consume => []
  | .atPath .take path | .atPath .fill path => [path]

/-- All potential mutations while the returned view stays live. -/
def Flow.targets : Flow → List Path
  | .exit _ => []
  | .next op rest => op.targets ++ rest.targets
  | .branch l r => l.targets ++ r.targets

/-- Observe any prefix, including the interval between a take and a fill. -/
inductive Prefix : Flow → Frame Nat → Frame Nat → Prop where
  /-- Stop at the current point. -/
  | stop {flow st} : Prefix flow st st
  /-- Follow an actual successful operation. -/
  | next {op rest before mid after} :
      step op before = some mid → Prefix rest mid after → Prefix (.next op rest) before after
  /-- Observe the first alternative. -/
  | left {l r before after} : Prefix l before after → Prefix (.branch l r) before after
  /-- Observe the second alternative. -/
  | right {l r before after} : Prefix r before after → Prefix (.branch l r) before after

variable {st final : Frame Nat} {view path : Path} {action : Access}

private theorem access_stable (safe : avoids view (Op.atPath action path).targets = true)
    (ran : access action path st = some final) :
    final.root.observe view = st.root.observe view := by
  induction path generalizing st final view with
  | nil =>
    cases action with
    | read =>
      simp [access, here] at ran
      rw [ran.2]
    | take | fill => simp [avoids, Op.targets, Overlap] at safe
  | cons key path ih =>
    obtain ⟨root, held, spent⟩ := st
    cases root with
    | hole | atom => simp [access] at ran
    | pair keys l r =>
      rw [access] at ran
      cases action with
      | read =>
        split at ran
        · obtain ⟨s, step, rfl⟩ := Option.map_eq_some_iff.mp ran
          have sub := ih (view := []) rfl step
          simp [Tree.observe, Value.read] at sub
          simp [Tree.observe, Tree.snapshot, sub]
        split at ran
        · obtain ⟨s, step, rfl⟩ := Option.map_eq_some_iff.mp ran
          have sub := ih (view := []) rfl step
          simp [Tree.observe, Value.read] at sub
          simp [Tree.observe, Tree.snapshot, sub]
        contradiction
      | take | fill =>
        cases view with
        | nil => simp [avoids, Op.targets, Overlap] at safe
        | cons head tail =>
          simp [avoids, Op.targets, Overlap] at safe
          split at ran
          · rename_i eq
            obtain ⟨s, step, rfl⟩ := Option.map_eq_some_iff.mp ran
            by_cases same : head = keys.left
            · subst head
              subst key
              have sub := ih (view := tail) (by simp_all [avoids, Op.targets, Overlap]) step
              simpa [Tree.observe, Tree.snapshot, Value.read] using sub
            · simp [Tree.observe, Tree.snapshot, Value.read, same]
          split at ran
          · rename_i ne eq
            obtain ⟨s, step, rfl⟩ := Option.map_eq_some_iff.mp ran
            by_cases same : head = keys.right
            · subst head
              subst key
              have sub := ih (view := tail) (by simp_all [avoids, Op.targets, Overlap]) step
              simpa [Tree.observe, Tree.snapshot, Value.read, ne] using sub
            · simp [Tree.observe, Tree.snapshot, Value.read, same]
          contradiction

/-- Even a temporary hole cannot invalidate a disjoint loan. -/
theorem step_stable {op : Op} (safe : avoids view op.targets = true)
    (ran : step op st = some final) : final.root.observe view = st.root.observe view := by
  cases op with
  | atPath => exact access_stable safe ran
  | consume =>
    obtain ⟨root, held, spent⟩ := st
    cases held <;> simp [step] at ran
    rw [← ran.2]

variable {flow : Flow}

/-- A complete execution is one of the prefixes covered by the view theorem. -/
theorem run_prefix {choices : Nat → Bool} {tag : Exit}
    (ran : run flow choices st = some (tag, final)) : Prefix flow st final := by
  induction flow generalizing st choices with
  | exit =>
    simp [run] at ran
    exact ran.2 ▸ Prefix.stop
  | next op rest ih =>
    obtain ⟨mid, step, done⟩ := Option.bind_eq_some_iff.mp ran
    exact .next step (ih done)
  | branch l r il ir =>
    rw [run] at ran
    split at ran
    · exact .left (il ran)
    · exact .right (ir ran)

/-- Disjoint moves preserve a view even while the mutable input is incomplete. -/
theorem Prefix.stable (ran : Prefix flow st final) (safe : avoids view flow.targets = true) :
    final.root.observe view = st.root.observe view := by
  induction ran with
  | stop => rfl
  | @next op rest before mid after step _ ih =>
    simp only [Flow.targets, avoids, List.all_append, Bool.and_eq_true] at safe
    exact (ih safe.2).trans (step_stable safe.1 step)
  | left _ ih =>
    simp only [Flow.targets, avoids, List.all_append, Bool.and_eq_true] at safe
    exact ih safe.1
  | right _ ih =>
    simp only [Flow.targets, avoids, List.all_append, Bool.and_eq_true] at safe
    exact ih safe.2

variable {n k : Nat} {p : Views n k} {s : Origins n k} {f : Fin n} {args : Fin k → Path}

/-- Check a move block that runs between the return and a later use. -/
def checkBorrowed (p : Views n k) (s : Origins n k) (f : Fin n) (args : Fin k → Path)
    (flow : Flow) (input : Frame Unit) : Bool :=
  check flow input && validateOrigins p s &&
    (lenders (s f) args).all fun path => avoids path flow.targets

/-- Checked transfers terminate with clean ownership on either exit. A returned
view stays readable at every intermediate point, including during a partial move. -/
theorem borrowed_moves_safe {mem : Owner → Value} {addr : Address} {v : Value}
    (ok : checkBorrowed p s f args flow st.erase = true)
    (initial : st.root.snapshot = some (mem .caller))
    (returned : Returns p mem 0 (incoming args) (p f) addr v) :
    (∀ choices, ∃ tag out, run flow choices st = some (tag, out) ∧ out.ready = true) ∧
    (∀ mid, Prefix flow st mid → mid.root.observe addr.path = some v) := by
  simp only [checkBorrowed, Bool.and_eq_true, List.all_eq_true] at ok
  refine ⟨moves_safe ok.1.1, ?_⟩
  obtain ⟨_, listed, read⟩ := no_frame_escape ok.1.2 returned
  intro mid ran
  rw [ran.stable (ok.2 addr.path listed), Tree.observe, initial]
  exact read

end Blood.Moves
