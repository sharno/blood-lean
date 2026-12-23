import Blood.Compiler.Scope.Decode

namespace Blood.Compiler.Scope

variable {p : ScopedProc} (v : Verified p) {before after : List Command} {s : State}

/-- Every cut of the decoded program is safe for arbitrary worker steps.
The proof does not assume that pending workers have already started. -/
theorem Verified.cut (atCut : v.plan.actions = before ++ after) :
    ∃ mid, run before initial = some mid ∧ run after mid = some v.final ∧ Safe mid := by
  have ran := v.ran
  rw [atCut, run, List.foldlM_append] at ran
  obtain ⟨mid, pre, post⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨mid, pre, post, run_safe safe_initial pre⟩

/-- Any parent action after the fork remains executable, with captures
stable for all workers that have not been joined. -/
theorem Verified.progress {cmd : Command} (position : v.plan.actions = before ++ cmd :: after)
    (ran : run before initial = some s) :
    ∃ out, step cmd s = some out ∧ Safe out := by
  obtain ⟨mid, eq, rest, valid⟩ := v.cut position
  cases eq.symm.trans ran
  rw [run, List.foldlM_cons] at rest
  obtain ⟨next, did, _⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨next, did, preservation valid did⟩

/-- At a real cancel operation the worker is still pending afterwards.
Its handle is no longer usable. It may execute any number of further
steps using exactly the original inputs. -/
theorem Verified.after_cancel {h : Handle} {j : Job}
    (position : v.plan.actions = before ++ .cancel h :: after)
    (ran : run before initial = some s) (present : Child.running j ∈ s.children)
    (selected : j.handle = h) :
    ∃ out, step (.cancel h) s = some out ∧ Child.cancelling j ∈ out.children ∧
      out.children.any (Child.owns h) = false ∧
      ∀ n, ∃ result, Machine.run j.worker.body n
        (Machine.start j.worker.body (j.worker.memory out.values)) = some result ∧
        Machine.Safe j.worker.body (j.worker.memory j.original) result := by
  obtain ⟨out, did, safe⟩ := v.progress position ran
  have pending : Child.cancelling j ∈ out.children := by
    simp only [step] at did
    split at did <;> try contradiction
    cases did
    exact List.mem_map.mpr ⟨.running j, present, by simp [Child.request, Child.owns, selected, Child.job]⟩
  refine ⟨out, did, pending, (cancelled did).2.1, fun n => ?_⟩
  have unchanged : j.worker.memory out.values = j.worker.memory j.original :=
    (safe _ pending).1.memory_eq
  rw [unchanged]
  exact Machine.sound j.worker.checked j.worker.scalar (j.worker.typed j.original) n

/-- The exact raw return can be reached and has no unjoined workers. -/
theorem Verified.closed :
    ∃ out value, run v.plan.actions initial = some out ∧ out.children = [] ∧
      out.frames = [] ∧ out.values (.temp v.plan.result) = some value := by
  obtain ⟨n, h⟩ := Option.isSome_iff_exists.mp v.result
  exact ⟨v.final, n, v.ran, v.joined.2, v.joined.1, h⟩

end Blood.Compiler.Scope
