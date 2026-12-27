import Blood.Compiler.Infer.Fresh.Forest

namespace Blood.Compiler.Infer.Fresh
open Occurs (State)

variable {nodes : List Ty} {a : Arena} {s : State} {v r : Var} {xs : List Var}
  {t : TypeId} {o : Origin} {k : Constraint}

/-- A read from the grown vector either observes the old entry or
both identifies the boundary index and reads the appended entry. -/
theorem split_hit {α : Type} {cells : List α} {i : Nat} {x last : α}
    (hit : (cells ++ [last])[i]? = some x) :
    cells[i]? = some x ∨ i = cells.length ∧ last = x := by
  by_cases inside : i < cells.length
  · exact .inl ((List.getElem?_append_left inside).symm.trans hit)
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  rw [List.length_append, List.length_singleton] at bound
  have eq : i = cells.length := by omega
  rw [eq, List.getElem?_concat_length] at hit
  exact .inr ⟨eq, Option.some.inj hit⟩

/-- Unbound is the only possible new label, so old bindings at all
other indices remain the only source of variable-to-type edges. -/
theorem old_binding {i : Nat} {u : TypeId}
    (hit : (publish a o k t).table.rows.slots[i]? = some (.bound u)) :
    a.table.rows.slots[i]? = some (.bound u) := by
  rcases split_hit hit with yes | ⟨_, bad⟩
  · exact yes
  · contradiction

theorem canonical (cols : Aligned a) :
    (publish a o k t).tys[(variableId a).index]? = some t := by
  change (a.tys ++ [t])[a.table.rows.slots.length]? = _
  rw [← cols.names, List.getElem?_concat_length]

theorem origin (cols : Aligned a) :
    (publish a o k t).origins[(variableId a).index]? = some o := by
  change (a.origins ++ [o])[a.table.rows.slots.length]? = _
  rw [← cols.origins, List.getElem?_concat_length]

theorem ready (old : Ready nodes a) (cols : Aligned a) :
    Ready (nodes ++ [node a]) (publish a o k (typeId nodes)) := by
  refine ⟨forest old.forest, ?_, ?_, ?_⟩
  · intro i u hit
    rcases split_hit hit with prior | ⟨_, eq⟩
    · simpa [publish] using Nat.lt_succ_of_lt (old.variables prior)
    · cases eq
      exact root.valid
  · intro u inside
    rcases split_index inside with before | rfl
    · obtain ⟨x, hit, row⟩ := old.canonical u before
      exact ⟨x, carry hit _, carry row _⟩
    · exact ⟨typeId nodes, canonical cols, List.getElem?_concat_length⟩
  · intro i u hit
    obtain ⟨row, prior, plain⟩ := old.bound (old_binding hit)
    exact ⟨row, carry prior _, plain⟩

end Blood.Compiler.Infer.Fresh
