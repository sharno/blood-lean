import Blood.Prove.Blocks.Scan

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

namespace Query

variable {g : Query} {tag : UInt32} {s : Scratch}

theorem Searched.pop_last (valid : g.Valid) {st : Stamps} {rest nodes : List Nat} {v : Nat}
    (inv : Searched g tag ⟨st, rest ++ [v], nodes⟩) :
    ∃ t, g.pop tag ⟨st, rest ++ [v], nodes⟩ = some t ∧ g.Searched tag t ∧
      processed t = processed ⟨st, rest ++ [v], nodes⟩ + 1 := by
  have member : v ∈ nodes := inv.pending (by simp)
  have path := inv.sound v member
  obtain ⟨t, step, front, ext, scanned⟩ :=
    inv.toFrontier.pop.scan valid (.inr path) (path.bound valid)
  refine ⟨t, by rw [Query.pop_last, step], ⟨front, ext.closed inv.seed, ?_⟩, ?_⟩
  · intro x seen finished
    obtain ⟨prior, absent⟩ := ext.done x seen finished
    by_cases same : x = v
    · exact same ▸ scanned
    · have old : x ∉ rest ++ [v] := by simp [same, show x ∉ rest from absent]
      exact ext.closed (inv.complete x prior old)
  · rw [ext.processed_eq]
    have len := (inv.bounds valid).1
    simp only [processed, List.length_append, List.length_cons, List.length_nil] at len ⊢
    omega

theorem Searched.advance (valid : g.Valid) (inv : g.Searched tag s) (active : s.stack ≠ []) :
    ∃ t, g.pop tag s = some t ∧ g.Searched tag t ∧ processed t = processed s + 1 := by
  obtain ⟨st, work, nodes⟩ := s
  change work ≠ [] at active
  cases eq : work.reverse with
  | nil => simp at eq; contradiction
  | cons v tail =>
    have rev := congrArg List.reverse eq
    simp only [List.reverse_reverse, List.reverse_cons] at rev
    subst work
    exact inv.pop_last valid

theorem Searched.done (inv : g.Searched tag s) (idle : s.stack = []) (p : Nat) :
    p ∈ s.nodes ↔ g.Between p := by
  refine ⟨inv.sound p, ?_⟩
  intro path
  induction path with
  | direct edge allowed => exact inv.seed _ edge allowed
  | step _ edge allowed ih => exact inv.complete _ ih (by simp [idle]) _ edge allowed

/-- Count the pops exactly, including exhausted runs. The induction
bound comes from the graph size. The use of fuel on the right is
a consequence of the invariant, independent of that bound. -/
theorem Searched.cost (valid : g.Valid) (inv : g.Searched tag s) {bound : Nat}
    (enough : g.count ≤ processed s + bound) :
    ∃ t, g.Searched tag t ∧ t.stack = [] ∧ processed s ≤ t.nodes.length ∧
      ∀ fuel, g.loop tag fuel s =
        if t.nodes.length ≤ processed s + fuel then some t else none := by
  induction bound generalizing s with
  | zero =>
    obtain ⟨work, size⟩ := inv.bounds valid
    unfold processed at enough
    have idle : s.stack = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨s, inv, idle, Nat.sub_le .., ?_⟩
    intro fuel
    cases fuel <;> simp [loop, iterateWhile, pending, processed, idle]
  | succ bound ih =>
    by_cases idle : s.stack = []
    · refine ⟨s, inv, idle, Nat.sub_le .., ?_⟩
      intro fuel
      cases fuel <;> simp [loop, iterateWhile, pending, processed, idle]
    obtain ⟨mid, pop, next, count⟩ := inv.advance valid idle
    obtain ⟨t, post, endLoop, lower, exactCost⟩ := ih next (by omega)
    have nonempty : s.stack.length > 0 := by
      have := mt List.length_eq_zero_iff.mp idle
      omega
    refine ⟨t, post, endLoop, by omega, ?_⟩
    intro fuel
    cases fuel with
    | zero =>
      simp [loop, iterateWhile, pending, nonempty]
      omega
    | succ n =>
      change iterateWhile pending (g.pop tag) (n+1) s = _
      rw [iterateWhile]
      simp only [pending, nonempty, decide_true, Option.bind_eq_bind, Option.bind_some,
        ↓reduceIte, pop]
      have adjust : processed s + (n+1) = processed mid + n := by omega
      rw [adjust]
      exact exactCost n

end Query

end Blood.Prove.Blocks
