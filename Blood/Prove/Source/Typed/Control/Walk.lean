import Blood.Prove.Source.Typed.Control.Loop

namespace Blood.Prove.Source.Typed.Control

/-- Run a bounded walk of exactly n steps. The index is proof-only:
it tracks additions, subtractions and arbitrary changes of locals.
Only reachable states require successful tests and updates. -/
theorem repeat_count {σ α : Type}
    {test : σ → Option Bool} {step : σ → Outcome σ α}
    {fuel n : Nat} (state : Nat → σ) (enough : n ≤ fuel)
    (guard : ∀ i, i ≤ n → test (state i) = some (decide (i < n)))
    (advance : ∀ i, i < n → step (state i) = some (.normal, state (i+1))) :
    repeatWhile test step fuel (state 0) = some (.normal, state n) := by
  apply repeat_mono enough
  induction n generalizing state with
  | zero =>
    rw [repeatWhile, guard 0 (Nat.le_refl _)]
    rfl
  | succ n ih =>
    rw [repeatWhile, guard 0 (Nat.zero_le _)]
    simp only [Nat.zero_lt_succ, decide_true, Option.bind_eq_bind, Option.bind_some,
      ite_true, advance _ (Nat.zero_lt_succ _), resume]
    exact ih (fun i => state (i+1)) (by omega)
      (fun i le => by simpa using guard (i+1) (Nat.succ_le_succ le))
      (fun i lt => advance _ (Nat.succ_lt_succ lt))

end Blood.Prove.Source.Typed.Control
