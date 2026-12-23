import Blood.Compiler.Infer.Occurs.Graph

namespace Blood.Compiler.Infer.Occurs

/-- Loop invariant at the *next* unread position. Keep the processed
prefix because it gives the closure argument when the queue drains. -/
structure Queue (g : Graph) (first : TypeId) (i : Nat) (s : Scratch) : Prop where
  /-- Future searches can recycle the vector. -/
  valid : s.Valid
  /-- Every physical node has a stamp. -/
  large : g.nodes.length ≤ s.seen.length
  /-- The end of the queue is reached exactly, never overshot. -/
  cursor : i ≤ s.work.length
  /-- Enqueued entries plus the unspent edges fit the initial allocation bound. -/
  budget : s.work.length + g.remaining s ≤ g.capacity
  /-- The queue started with this id. -/
  initial : first ∈ s.work
  /-- No unrelated entry appears, including on cyclic graphs. -/
  reached : ∀ x ∈ s.work, (g.search first).Reaches x
  /-- Each processed in-range head has a stamp. -/
  scanned : ∀ x ∈ s.work.take i, g.key x < g.nodes.length → s.visited (g.key x) = true
  /-- A marked row was tested and its entire successor list was enqueued. -/
  closed : ∀ k, k < g.nodes.length → s.visited k = true →
    g.matchesAt k = false ∧ g.children k ⊆ s.work

namespace Queue
variable {g : Graph} {first t : TypeId} {s : Scratch} {i : Nat}

theorem beginWalk (valid : s.Valid) (g : Graph) (first : TypeId) :
    Queue g first 0 (s.start g.nodes.length first) := by
  refine ⟨valid.start _ _, ?_, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Scratch.start_length]
    exact Nat.le_max_right _ _
  · rw [Scratch.start_work, List.length_singleton, Nat.add_comm, g.fresh_cost valid]
    exact Nat.le_refl _
  · simp [Scratch.start_work]
  · intro x member
    rw [Scratch.start_work, List.mem_singleton] at member
    subst x
    exact .start
  · simp
  · intro k _ marked
    rw [valid.unseen] at marked
    contradiction

theorem bounded (q : Queue g first i s) : s.work.length ≤ g.capacity :=
  Nat.le_trans (Nat.le_add_right _ _) q.budget

theorem hit (q : Queue g first i s) (current : s.work[i]? = some t)
    (matchesRow : g.matchesAt (g.key t) = true) : g.Contains first :=
  ⟨t, q.reached _ (List.mem_of_getElem? current), matchesRow⟩

/-- A finished prefix covers the entire reachable graph. The proof
does not require a topological ordering of the types. -/
theorem exhausted (q : Queue g first i s) (done : i = s.work.length) : ¬ g.Contains first := by
  have allScanned := q.scanned
  rw [done, List.take_length] at allScanned
  have closed : ∀ x ∈ s.work, g.matchesAt (g.key x) = false ∧ g.children (g.key x) ⊆ s.work := by
    intro x hx
    by_cases valid : g.key x < g.nodes.length
    · exact q.closed _ valid (allScanned _ hx valid)
    · obtain ⟨empty, miss⟩ := Graph.missing (g := g) (Nat.le_of_not_gt valid)
      exact ⟨miss, by simp [empty]⟩
  rintro ⟨t, path, found⟩
  have member : t ∈ s.work := by
    clear found
    induction path with
    | start => exact q.initial
    | edge _ step prior => exact (closed _ prior).2 step
  rw [(closed _ member).1] at found
  contradiction

theorem skip (q : Queue g first i s) (current : s.work[i]? = some t)
    (known : g.key t < g.nodes.length → s.visited (g.key t) = true) : Queue g first (i+1) s := by
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp current
  refine { q with cursor := inside, scanned := ?_ }
  rw [List.take_succ_eq_append_getElem inside, eq]
  intro x member
  rcases List.mem_append.mp member with old | last
  · exact q.scanned x old
  · rw [List.mem_singleton.mp last]
    exact known

/-- Scanning a new nonmatching head appends all of its children once.
A duplicate later in the same queue can only take the skip branch. -/
theorem extend (q : Queue g first i s) (current : s.work[i]? = some t)
    (valid : g.key t < g.nodes.length) (fresh : s.visited (g.key t) = false)
    (miss : g.matchesAt (g.key t) = false) :
    Queue g first (i+1) ((s.mark (g.key t)).enqueue (g.children (g.key t))) := by
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp current
  have room := Nat.lt_of_lt_of_le valid q.large
  have spent := Graph.spend valid q.large fresh
  have after (k : Nat) :
      ((s.mark (g.key t)).enqueue (g.children (g.key t))).visited k =
        (decide (g.key t = k) || s.visited k) := Scratch.visited_mark s room k
  refine ⟨q.valid.mark _, ?_, ?_, ?_, List.mem_append_left _ q.initial, ?_, ?_, ?_⟩
  · simpa [Scratch.mark, Scratch.enqueue] using q.large
  · simp [Scratch.enqueue, Scratch.mark]
    omega
  · change (s.work ++ g.children (g.key t)).length + g.remaining (s.mark (g.key t)) ≤ _
    rw [List.length_append]
    have budget := q.budget
    omega
  · intro x member
    rcases List.mem_append.mp member with old | child
    · exact q.reached _ old
    · exact .edge (q.reached t (List.mem_of_getElem? current)) child
  · intro x member inRange
    change x ∈ (s.work ++ _).take (i+1) at member
    rw [List.take_append_of_le_length inside, List.take_succ_eq_append_getElem inside, eq] at member
    rw [after]
    rcases List.mem_append.mp member with old | last
    · simp [q.scanned _ old inRange]
    · simp [List.mem_singleton.mp last]
  · intro k hk marked
    rw [after, Bool.or_eq_true, decide_eq_true_eq] at marked
    rcases marked with rfl | old
    · exact ⟨miss, fun _ h => List.mem_append_right _ h⟩
    · obtain ⟨failed, subset⟩ := q.closed k hk old
      exact ⟨failed, fun _ h => List.mem_append_left _ (subset h)⟩

end Queue
end Blood.Compiler.Infer.Occurs
