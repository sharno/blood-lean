import Blood.Compiler.Scope.Preservation

/-! A worker may run before or after any parent action. Its input is
reconstructed from live parent slots, with the original fork snapshot used
only in the theorem. -/
namespace Blood.Compiler.Scope

/-- Resolve a worker address to its captured parent local. -/
def Worker.source (w : Worker) (a : Address) : Option Nat :=
  match a.root, a.steps with
  | .local k, [] => w.captures[k]?
  | .local _, _ :: _ | .temp _, _ | .arena _, _ => none

/-- Non-input slots are uninitialized in the ownership state. Zero is
used only for their inert payloads. A stable job has every input present. -/
def Worker.memory (w : Worker) (values : Values) : Memory where
  value a := match (w.source a).bind (fun i => values (.local i)) with
    | some n => n.val
    | none => 0
  length _ := 0

theorem Worker.typed (w : Worker) (values : Values) : (w.memory values).Typed w.body := by
  rintro ⟨root, path⟩ ty declared bits env
  have zero := cleared_typed w.body (fun _ => 0) _ ty declared bits env
  cases root with
  | temp | arena => exact zero
  | «local» i =>
    cases path with
    | cons => exact zero
    | nil =>
      simp only [memory, source, Place.address, List.map_nil]
      cases found : w.captures[i]? with
      | none => exact zero
      | some k =>
        have arg := w.types.2.2 i (List.getElem?_eq_some_iff.mp found).choose
        cases declared.symm.trans arg
        simp only [Option.bind_some]
        cases values (.local k) with
        | none => exact zero
        | some v => exact v.isLt

variable {s : State} {c : Child} {j : Job} {values : Values}

/-- Actual workers see the word present at fork, independently of how far
the parent and the other workers have run. -/
theorem Safe.observes (ok : Safe s) (member : c ∈ s.children)
    {k i : Nat} (capture : c.job.worker.captures[k]? = some i) :
    ∃ v, s.values (.local i) = some v ∧ c.job.original (.local i) = some v ∧
      (c.job.worker.memory s.values).value ⟨.local k, []⟩ = v.val := by
  obtain ⟨v, cur, orig⟩ := (ok c member).1 i (List.mem_of_getElem? capture)
  exact ⟨v, cur, orig, by simp [Worker.memory, Worker.source, capture, cur]⟩

/-- Equivalence of entire initial memories follows from capture stability.
No equality on uncaptured parent slots is required. -/
theorem Job.Stable.memory_eq (stable : j.Stable values) :
    j.worker.memory values = j.worker.memory j.original := by
  unfold Worker.memory
  congr 1
  funext a
  cases found : j.worker.source a with
  | none => rfl
  | some k =>
    have mem : k ∈ j.worker.captures := by
      unfold Worker.source at found
      split at found <;> try contradiction
      exact List.mem_of_getElem? found
    obtain ⟨word, cur, orig⟩ := stable k mem
    simp [cur, orig]

/-- A worker can yield and resume with exactly the behavior of one
uninterrupted run, including early traps and completed returns. -/
theorem resume (b : Body) (st : Machine.State) (a b' : Nat) :
    (Machine.run b a st).bind (Machine.run b b') = Machine.run b (a + b') st := by
  induction a generalizing st with
  | zero => simp [Machine.run]
  | succ n ih =>
    rw [Nat.succ_add]
    cases st with
    | live pc f =>
      simp only [Machine.run]
      cases Machine.step b pc f with
      | none => rfl
      | some next => exact ih next
    | trapped | returned => cases b' <;> rfl

/-- A worker which previously ran for `elapsed` steps can continue at
any later parent cut where its loan is pending. This includes a cancelled
worker. The new state is safe and agrees with using the current parent
values for the entire observation. -/
theorem Safe.resume_worker (ok : Safe s) (member : c ∈ s.children)
    {st : Machine.State} {elapsed : Nat} (extra : Nat)
    (prior : Machine.run c.job.worker.body elapsed
      (Machine.start c.job.worker.body (c.job.worker.memory c.job.original)) = some st) :
    ∃ out, Machine.run c.job.worker.body extra st = some out ∧
      Machine.run c.job.worker.body (elapsed + extra)
        (Machine.start c.job.worker.body (c.job.worker.memory s.values)) = some out ∧
      Machine.Safe c.job.worker.body (c.job.worker.memory c.job.original) out := by
  have eq := (ok c member).1.memory_eq
  obtain ⟨out, ran, safe⟩ := Machine.sound c.job.worker.checked c.job.worker.scalar
    (c.job.worker.typed c.job.original) (elapsed + extra)
  refine ⟨out, ?_, by rw [eq]; exact ran, safe⟩
  rwa [← resume, prior, Option.bind_some] at ran

end Blood.Compiler.Scope
