import Blood.Compiler.Own.Vacancies.Paths

namespace Blood.Compiler.Own.Vacancies

theorem insert_length (xs : List Row) (v : Row) : (insert xs v).length ≤ xs.length + 1 := by
  unfold insert
  split <;> simp

theorem merge_length (xs ys : List Row) : (merge xs ys).length ≤ xs.length + ys.length := by
  induction ys generalizing xs with
  | nil => simp [merge]
  | cons v vs ih =>
    change (merge (insert xs v) vs).length ≤ _
    have := ih (insert xs v)
    have := insert_length xs v
    rw [List.length_cons]
    omega

theorem join_length (xs ys : List Row) : (join xs ys).length ≤ xs.length + ys.length := by
  unfold join
  exact Nat.le_trans (merge_length _ _) (by simp)

theorem transfer_length (xs : List Row) (e : Event) : (step xs e).length ≤ xs.length + 1 := by
  cases e with
  | remove k =>
    simp only [step, take]
    split
    · omega
    · exact insert_length _ _
  | store s =>
    simp only [step, refill]
    split
    · simp
    · exact Nat.le_trans (List.length_filter_le ..) (Nat.le_succ _)

theorem replay_length (events : List Event) : (replay events).length ≤ events.length := by
  suffices ∀ xs, (events.foldl step xs).length ≤ xs.length + events.length by
    simpa [replay] using this []
  induction events with
  | nil => exact fun _ => Nat.le_refl _
  | cons e es ih =>
    intro xs
    rw [List.foldl_cons, List.length_cons]
    exact Nat.le_trans (ih _) (by have := transfer_length xs e; omega)

/-- One conservative bound covers every intermediate vector, independently
of duplicate elimination and the order in which edges arrive. -/
def cost (updates : List (List Row)) := (updates.map List.length).sum

theorem fold_length (xs : List Row) (updates : List (List Row)) :
    (updates.foldl join xs).length ≤ xs.length + cost updates := by
  induction updates generalizing xs with
  | nil => simp [cost]
  | cons y ys ih =>
    rw [List.foldl_cons]
    have size : cost (y :: ys) = y.length + cost ys := by simp [cost]
    rw [size]
    exact Nat.le_trans (ih _) (by have := join_length xs y; omega)

theorem cost_replay (paths : List (List Event)) :
    cost (paths.map replay) ≤ (paths.map List.length).sum := by
  induction paths with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [cost, List.map_cons, List.sum_cons] at *
    exact Nat.add_le_add (replay_length _) ih

end Blood.Compiler.Own.Vacancies
