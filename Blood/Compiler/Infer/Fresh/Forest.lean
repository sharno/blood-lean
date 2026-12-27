import Blood.Compiler.Infer.Fresh.Model

namespace Blood.Compiler.Infer.Fresh
open Occurs (State)

variable {nodes : List Ty} {a : Arena} {s : State} {v r : Var} {xs : List Var}
  {t : TypeId} {o : Origin} {k : Constraint}

/-- Any previously present cell stays at its old index. -/
theorem carry {α : Type} {cells : List α} {i : Nat} {x : α} (hit : cells[i]? = some x) (extra : α) :
    (cells ++ [extra])[i]? = some x :=
  (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose).trans hit

/-- No path can cross to the new singleton. -/
theorem path (old : Chain a.table.rows.slots v xs r) :
    Chain (publish a o k t).table.rows.slots v xs r := by
  induction old with
  | here ok =>
    obtain ⟨z, hit, endAt⟩ := ok
    exact .here ⟨z, carry hit _, endAt⟩
  | via edge _ ih => exact .via (carry edge _) ih

theorem split_index (inside : v.index < (publish a o k t).table.rows.slots.length) :
    v.index < a.table.rows.slots.length ∨ v = variableId a := by
  simp only [publish, List.length_append, List.length_singleton] at inside
  cases v
  simp only [variableId, Var.mk.injEq] at inside ⊢
  omega

theorem forest (old : Forest a.table.rows.slots) : Forest (publish a o k t).table.rows.slots := by
  intro u inside
  rcases split_index inside with yes | rfl
  · obtain ⟨ys, w, prior⟩ := old u yes
    exact ⟨ys, w, path prior⟩
  · exact ⟨[], _, .here root⟩

/-- The population of any existing class stays the same. The one new
representative contributes exactly its own index to the count. -/
theorem population_eq (old : Forest a.table.rows.slots) (v : Var) :
    population (publish a o k t).table.rows.slots v =
      population a.table.rows.slots v + (if variableId a = v then 1 else 0) := by
  let slots := (publish a o k t).table.rows.slots
  have kept : (List.range a.table.rows.slots.length).countP
      (fun i => decide (climb slots slots.length ⟨i⟩ = v)) = population a.table.rows.slots v := by
    apply List.countP_congr
    intro i mem
    obtain ⟨_, _, before⟩ := old ⟨i⟩ (List.mem_range.mp mem)
    rw [(path (o := o) (k := k) (t := t) before).selected, before.selected]
  have self : climb slots slots.length (variableId a) = variableId a :=
    (Chain.here root).selected
  have len : slots.length = a.table.rows.slots.length + 1 := by simp [slots, publish]
  change population slots v = _
  unfold population
  conv => lhs; arg 2; rw [len, List.range_succ]
  rw [List.countP_append, kept]
  have same : Var.mk a.table.rows.slots.length = variableId a := rfl
  simp only [List.countP_singleton, same, self, decide_eq_true_eq]
  rfl

theorem ranked (valid : Forest a.table.rows.slots) (old : Ranked a)
    (room : a.table.rows.slots.length + 1 < 2^64) : Ranked (publish a o k t) := by
  refine ⟨by simp [publish, old.aligned], by simpa [publish] using room, ?_⟩
  intro u rank atRoot hit
  rw [population_eq valid]
  rcases split_index atRoot.valid with inside | rfl
  · obtain ⟨slot, was, term⟩ := atRoot
    change (a.table.rows.slots ++ [_])[u.index]? = some slot at was
    rw [List.getElem?_append_left inside] at was
    have prior : u.index < a.table.rows.ranks.length := by rw [old.aligned]; exact inside
    change (a.table.rows.ranks ++ [0])[u.index]? = some rank at hit
    rw [List.getElem?_append_left prior] at hit
    exact Nat.le_trans (old.mass ⟨slot, was, term⟩ hit) (Nat.le_add_right _ _)
  · change (a.table.rows.ranks ++ [0])[a.table.rows.slots.length]? = some rank at hit
    rw [← old.aligned, List.getElem?_concat_length] at hit
    cases hit
    simp

end Blood.Compiler.Infer.Fresh
