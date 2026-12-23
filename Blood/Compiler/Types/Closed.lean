import Blood.Compiler.Types.Children
import Blood.Compiler.Typing

/-! Graph validity used by comparison. Cycles, repeated IDs and duplicate
structural nodes are permitted. This is weaker than full CFG validation. -/
namespace Blood.Compiler.Types

/-- A table without inference variables or dangling child edges. -/
def Closed (table : List Ty) : Prop :=
  ∀ t ∈ table, t.layer.resolved = true ∧ ∀ i ∈ t.children, i < table.length

/-- A computable check of the two requirements. -/
def closed (table : List Ty) : Bool :=
  table.all fun t => t.layer.resolved && t.children.all fun i => decide (i < table.length)

theorem closed_iff (table : List Ty) : closed table = true ↔ Closed table := by
  simp [closed, Closed, List.all_eq_true]

variable {table : List Ty} {row i : Nat} {t : Ty}

/-- Every child of a present node has a definition. -/
theorem Closed.child (valid : Closed table) (here : table[row]? = some t)
    (kid : i ∈ t.children) : ∃ u, table[i]? = some u :=
  ⟨_, List.getElem?_eq_getElem ((valid _ (List.mem_of_getElem? here)).2 _ kid)⟩

private theorem callback_bound {b : Body} (ok : b.callbackType i = true) : i < b.types.length := by
  obtain ⟨_, atId, _⟩ := (Option.any_eq_true _ _).mp ok
  exact (List.getElem?_eq_some_iff.mp atId).choose

private theorem supports_edges {b : Body} (ok : b.supports t = true) :
    t.layer.resolved = true ∧ ∀ i ∈ t.children, i < b.types.length := by
  unfold Body.supports at ok
  split at ok <;> try contradiction
  all_goals simp only [Ty.children, Ty.layer, Layer.resolved, Layer.children,
    List.mem_singleton, List.not_mem_nil, forall_eq, false_implies, implies_true, and_self,
    true_and]
  · obtain ⟨_, atId, _⟩ := (Option.any_eq_true _ _).mp ok
    exact (List.getElem?_eq_some_iff.mp atId).choose
  · obtain ⟨_, atId⟩ := Option.isSome_iff_exists.mp ok
    exact (List.getElem?_eq_some_iff.mp atId).choose
  · obtain ⟨_, atId⟩ := Option.isSome_iff_exists.mp ok
    exact (List.getElem?_eq_some_iff.mp atId).choose
  · simp only [Bool.and_eq_true, List.all_eq_true] at ok
    intro k member
    rcases List.mem_append.mp member with formal | result
    · obtain ⟨⟨mode, id⟩, mem, rfl⟩ := List.mem_map.mp formal
      exact callback_bound (ok.2 (mode, id) mem).2
    · rw [List.mem_singleton.mp result]
      exact callback_bound ok.1.2

/-- The existing graph verifier discharges the comparison precondition. -/
theorem typed_closed {b : Body} (ok : b.typed = true) : Closed b.types := by
  simp only [Body.typed, Bool.and_eq_true, List.all_eq_true] at ok
  exact fun t mem => supports_edges (ok.1.1.1.2 t mem)

end Blood.Compiler.Types
