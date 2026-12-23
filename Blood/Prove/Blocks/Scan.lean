import Blood.Prove.Blocks.Frontier

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

namespace Query

/-- All relevant predecessors of the given vertex have been discovered. -/
def ClosedAt (g : Query) (s : Scratch) (v : Nat) : Prop :=
  ∀ p, g.Edge p v → g.stop ≠ some p → p ∈ s.nodes

/-- The seed has been scanned and so has every completed vertex.
This invariant is required at loop boundaries, not inside a scan. -/
structure Searched (g : Query) (tag : UInt32) (s : Scratch) : Prop
    extends g.Frontier tag s where
  /-- All original predecessors were handled. -/
  seed : g.ClosedAt s g.target
  /-- Removing a block from the stack creates an obligation to scan it. -/
  complete : ∀ v ∈ s.nodes, v ∉ s.stack → g.ClosedAt s v

variable {g : Query} {s t : Scratch} {tag : UInt32} {v p : Nat}

theorem Growth.closed (ext : Growth s t) (ok : g.ClosedAt s v) : g.ClosedAt t v :=
  fun i edge allowed => ext.nodes (ok i edge allowed)

theorem extend_path (head : v = g.target ∨ g.Between v) (edge : g.Edge p v)
    (allowed : g.stop ≠ some p) : g.Between p := by
  rcases head with rfl | path
  · exact .direct edge allowed
  · exact .step path edge allowed

theorem Frontier.visit_one (front : Frontier g tag s) (valid : g.Valid)
    (head : v = g.target ∨ g.Between v) (edge : g.Edge p v) :
    ∃ t, g.visit tag s p = some t ∧ g.Frontier tag t ∧ Growth s t ∧
      (g.stop ≠ some p → p ∈ t.nodes) := by
  rw [visit]
  split
  · exact ⟨s, rfl, front, .refl s, fun h => False.elim (h ‹_›)⟩
  · rename_i allowed
    have path := extend_path head edge allowed
    by_cases marked : p ∈ s.nodes
    · rw [(front.exact p).mpr marked]
      exact ⟨s, by simp, front, .refl s, fun _ => marked⟩
    · have inside := Nat.lt_of_lt_of_le (edge.source valid) front.room
      have neq : s.stamps.cells[p] ≠ tag := by
        intro eq
        exact marked ((front.exact p).mp ((List.getElem?_eq_getElem inside).trans (congrArg some eq)))
      obtain ⟨t, update, post, ext, member⟩ := front.discover valid path marked
      refine ⟨t, ?_, post, ext, fun _ => member⟩
      simp [List.getElem?_eq_getElem inside, neq, update]

/-- A row scan grows both vectors by the same amount. This includes
duplicate edges, self loops and edges whose source is the stop vertex. -/
theorem Frontier.sweep (front : Frontier g tag s) (valid : g.Valid)
    (head : v = g.target ∨ g.Between v) (positions : List Nat)
    (row : ∀ i ∈ positions, ∃ p, g.predAt i = some p ∧ g.Edge p v) :
    ∃ t, positions.foldlM (g.entry tag) s = some t ∧ g.Frontier tag t ∧ Growth s t ∧
      ∀ i ∈ positions, ∀ p, g.predAt i = some p → g.stop ≠ some p → p ∈ t.nodes := by
  induction positions generalizing s with
  | nil => exact ⟨s, rfl, front, .refl s, by simp⟩
  | cons i rest ih =>
    obtain ⟨p, hit, edge⟩ := row i (by simp)
    obtain ⟨mid, step, inv, first, seen⟩ := front.visit_one valid head edge
    obtain ⟨t, finish, post, more, tail⟩ := ih inv (fun j h => row j (List.mem_cons_of_mem i h))
    refine ⟨t, ?_, post, first.trans more, ?_⟩
    · have init : g.entry tag s i = some mid := by simp [entry, hit, step]
      simp only [List.foldlM_cons, init, Option.bind_eq_bind, Option.bind_some, finish]
    · intro j member x found allowed
      rcases List.mem_cons.mp member with same | later
      · subst j
        rw [hit] at found
        cases found
        exact more.nodes (seen allowed)
      · exact tail j later x found allowed

theorem Frontier.scan (front : Frontier g tag s) (valid : g.Valid)
    (head : v = g.target ∨ g.Between v) (bound : v < g.count) :
    ∃ t, g.scan tag v s = some t ∧ g.Frontier tag t ∧ Growth s t ∧ g.ClosedAt t v := by
  obtain ⟨positions, row⟩ := valid.row bound
  have entries (i : Nat) (inside : i ∈ positions) : ∃ p, g.predAt i = some p ∧ g.Edge p v := by
    obtain ⟨p, found, _⟩ := row.valid i inside
    exact ⟨p, found, (row.edges p).mpr ⟨i, inside, found⟩⟩
  obtain ⟨t, finish, inv, ext, seen⟩ := front.sweep valid head positions entries
  refine ⟨t, ?_, inv, ext, ?_⟩
  · simp [Query.scan, row.bounds, finish]
  · intro p edge allowed
    obtain ⟨i, member, found⟩ := (row.edges p).mp edge
    exact seen i member p found allowed

/-- Termination measure. The difference counts exactly the vertices
which have already been popped. -/
def processed (s : Scratch) : Nat := s.nodes.length - s.stack.length

theorem Growth.processed_eq (h : Growth s t) : processed t = processed s := by
  have := h.balance
  unfold processed
  omega

theorem Frontier.seed {st : Stamps} (issued : Stamps.Issued g.count tag st)
    (valid : g.Valid) (bound : g.target < g.count) :
    ∃ t, g.scan tag g.target ⟨st, [], []⟩ = some t ∧ g.Searched tag t ∧ processed t = 0 := by
  obtain ⟨t, scan, inv, ext, closed⟩ := (initial issued).scan valid (.inl rfl) bound
  refine ⟨t, scan, ⟨inv, closed, ?_⟩, ext.processed_eq⟩
  intro v member finished
  cases (ext.done v member finished).1

end Query

end Blood.Prove.Blocks
