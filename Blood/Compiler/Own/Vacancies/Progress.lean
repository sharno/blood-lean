import Blood.Compiler.Own.Vacancies.Stable

namespace Blood.Compiler.Own.Vacancies

/-- One unit when a witness first arrives, another when it becomes uncertain. -/
def weight (xs : List Row) : Nat := xs.length + xs.countP Row.maybe

/-- All keys that can be produced by a particular body. Repeated takes of
one instruction and loop revisits do not require new keys. -/
def Within (keys : List Key) (xs : List Row) : Prop := xs.map Row.key ⊆ keys

variable {xs ys : List Row} {keys : List Key}

theorem weight_le (unique : Unique xs) (bounded : Within keys xs) :
    weight xs ≤ 2 * keys.length := by
  have len := List.Nodup.length_le_of_subset unique bounded
  rw [List.length_map] at len
  have := List.countP_le_length (l := xs) (p := Row.maybe)
  unfold weight
  omega

theorem join_within (a : Within keys xs) (b : Within keys ys) : Within keys (join xs ys) := by
  intro k h
  rw [← key_mem, join_keys, Bool.or_eq_true] at h
  exact h.elim (fun hit => a (key_mem.mp hit)) (fun hit => b (key_mem.mp hit))

theorem mark_progress (xs ys : List Row) :
    xs.map (weaken ys) = xs ∨ weight xs < weight (xs.map (weaken ys)) := by
  induction xs with
  | nil => exact .inl rfl
  | cons v vs ih =>
    have bit : (weaken ys v).maybe = true ∨ weaken ys v = v := by
      cases h : v.maybe <;> cases d : definite ys v.key.slot <;>
        simp [weaken, h, d]
      rw [← h]
    rcases ih with same | more
    · rw [List.map_cons, same]
      rcases bit with yes | eq
      · cases b : v.maybe
        · right
          simp [weight, b, yes]
        · left
          rw [show weaken ys v = v from by simp [weaken, b]; rw [← b]]
      · exact .inl (by rw [eq])
    · right
      rcases bit with yes | eq
      · simp [weight, List.countP_cons, yes] at more ⊢
        split <;> omega
      · simp [weight, List.countP_cons, eq] at more ⊢
        omega

theorem join_progress (xs ys : List Row) :
    join xs ys = xs ∨ weight xs < weight (join xs ys) := by
  obtain ⟨tail, he⟩ := merge_prefix (xs.map (weaken ys)) (ys.map (weaken (xs.map (weaken ys))))
  unfold join
  rw [← he]
  rcases mark_progress xs ys with same | more
  · rw [same]
    cases tail with
    | nil => exact .inl (by simp)
    | cons v rest =>
      right
      simp [weight, List.countP_append]
      omega
  · right
    simp only [weight, List.length_append, List.countP_append] at *
    omega

/-- Number of times a successor would need rescheduling because its
vacancy vector changed, ignoring its independent first reachability event. -/
def changes : List Row → List (List Row) → Nat
  | _, [] => 0
  | xs, ys :: rest =>
    (if join xs ys = xs then 0 else 1) + changes (join xs ys) rest

theorem changes_bound {updates : List (List Row)} (unique : Unique xs)
    (start : Within keys xs) (finite : ∀ ys ∈ updates, Within keys ys) :
    weight xs + changes xs updates ≤ 2 * keys.length := by
  induction updates generalizing xs with
  | nil => exact weight_le unique start
  | cons ys rest ih =>
    have bound := ih (join_unique unique ys) (join_within start (finite ys List.mem_cons_self))
      (fun zs hz => finite zs (List.mem_cons_of_mem _ hz))
    rw [changes]
    split
    · rename_i h
      simpa [h] using bound
    · rename_i h
      have := (join_progress xs ys).resolve_left h
      omega

end Blood.Compiler.Own.Vacancies
