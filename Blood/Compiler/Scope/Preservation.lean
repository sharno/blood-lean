import Blood.Compiler.Scope.Model

namespace Blood.Compiler.Scope

variable {s out : State} {h : Handle} {f : FrameId} {c : Child} {i : Nat}

/-- The parent cannot write a captured slot while any of its workers is
still pending. This applies to a cancelling worker just as to a running one. -/
theorem locked (alive : c ∈ s.children) (uses : i ∈ c.job.worker.captures) :
    s.free (.local i) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have conflict := List.all_eq_true.mp (List.all_eq_true.mp ok c alive) i uses
  simp at conflict

/-- Sending a cancellation request preserves all jobs in the scope. -/
theorem cancelled (ok : step (.cancel h) s = some out) :
    out.children.map Child.job = s.children.map Child.job ∧
    out.children.any (Child.owns h) = false ∧ out.values = s.values := by
  simp only [step] at ok
  split at ok <;> try contradiction
  cases ok
  simp only [List.map_map, Function.comp_def, Child.job_request, List.any_map, true_and, and_true]
  apply List.any_eq_false.mpr
  intro child _
  simp only [Child.request]
  split
  · simp [Child.owns]
  · assumption

/-- The join for another frame cannot release a worker. -/
theorem joined (ok : step (.join f) s = some out) :
    c ∈ out.children ↔ c ∈ s.children ∧ c.job.frame ≠ f := by
  simp only [step] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  simp

private theorem assigned {r : Root} {n : Blood.Scalar.U64}
    (valid : Safe s) (ok : s.assign r n = some out) : Safe out := by
  unfold State.assign at ok
  split at ok <;> try contradiction
  rename_i free
  cases ok
  intro child present
  obtain ⟨stable, frame⟩ := valid child present
  refine ⟨?_, frame⟩
  intro key captured
  have apart : Root.local key ≠ r := by
    rintro rfl
    rw [locked (s := s) present captured] at free
    contradiction
  obtain ⟨v, current, old⟩ := stable key captured
  exact ⟨v, by simpa [apart] using current, old⟩

private theorem cleared {ids : List Nat} (valid : Safe s) (ok : s.clear ids = some out) :
    Safe out := by
  unfold State.clear at ok
  split at ok <;> try contradiction
  rename_i free
  cases ok
  intro child present
  obtain ⟨stable, frame⟩ := valid child present
  refine ⟨?_, frame⟩
  intro key captured
  have apart : key ∉ ids := by
    intro killed
    have writable := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp free key killed)).1).1
    rw [locked (s := s) present captured] at writable
    contradiction
  obtain ⟨v, current, old⟩ := stable key captured
  exact ⟨v, by simpa [apart] using current, old⟩

/-- Every successful parent action preserves all outstanding loans. -/
theorem preservation {cmd : Command} (valid : Safe s) (ok : step cmd s = some out) : Safe out := by
  cases cmd with
  | literal => exact assigned valid ok
  | read =>
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp ok
    exact assigned valid stored
  | fill src dst =>
    obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨next, stored, result⟩ := Option.bind_eq_some_iff.mp more
    cases result
    intro child present
    obtain ⟨stable, frame⟩ := assigned valid stored child present
    exact ⟨fun i mem => stable i mem, frame⟩
  | clear => exact cleared valid ok
  | enter =>
    simp only [step] at ok
    split at ok <;> try contradiction
    cases ok
    intro child present
    obtain ⟨stable, frame⟩ := valid child present
    exact ⟨stable, List.mem_cons_of_mem _ frame⟩
  | fork frame handle w =>
    simp only [step] at ok
    split at ok <;> try contradiction
    rename_i active
    simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at active
    cases ok
    intro child present
    rcases List.mem_cons.mp present with rfl | earlier
    · refine ⟨?_, active.1.1⟩
      intro k captured
      obtain ⟨v, eq⟩ := Option.isSome_iff_exists.mp (active.2 k captured)
      exact ⟨v, eq, eq⟩
    · exact valid _ earlier
  | cancel handle =>
    simp only [step] at ok
    split at ok <;> try contradiction
    cases ok
    intro child present
    obtain ⟨job, mem, rfl⟩ := List.mem_map.mp present
    simpa only [Child.job_request] using valid job mem
  | join frame =>
    simp only [step] at ok
    split at ok <;> try contradiction
    rename_i head tail stack
    split at ok <;> try contradiction
    rename_i enabled
    have eq := eq_of_beq (Bool.and_eq_true_iff.mp enabled).1
    subst head
    cases ok
    intro child present
    obtain ⟨mem, other⟩ := List.mem_filter.mp present
    obtain ⟨stable, held⟩ := valid _ mem
    rw [stack] at held
    exact ⟨stable, (List.mem_cons.mp held).resolve_left (bne_iff_ne.mp other)⟩

theorem run_safe {commands : List Command} (valid : Safe s)
    (ran : run commands s = some out) : Safe out := by
  induction commands generalizing s with
  | nil =>
    cases ran
    exact valid
  | cons cmd tail ih =>
    rw [run, List.foldlM_cons] at ran
    obtain ⟨mid, did, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact ih (preservation valid did) rest

theorem safe_initial : Safe initial := by simp [Safe, initial]

end Blood.Compiler.Scope
