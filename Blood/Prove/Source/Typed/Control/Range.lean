import Blood.Prove.Source.Typed.Control.Loop

namespace Blood.Prove.Source.Typed.Control

/-- Run a range whose state is indexed by the prefix already visited
and the suffix still to visit. The actual source sees only the integer
index. The logical partition supplies an element at that exact index. -/
theorem range_partition {σ α β : Type} {step : Nat → σ → Outcome σ β}
    (xs : List α) (base : Nat) (state : List α → List α → σ)
    (advance : ∀ seen x rest, xs = seen ++ x :: rest →
      step (base + seen.length) (state seen (x :: rest)) =
        some (.normal, state (seen ++ [x]) rest)) :
    forRange step base xs.length (state [] xs) = some (.normal, state xs []) := by
  suffices walk : ∀ seen rest, xs = seen ++ rest →
      forRange step (base + seen.length) rest.length (state seen rest) =
        some (.normal, state xs []) from
    walk [] xs rfl
  intro seen rest
  induction rest generalizing seen with
  | nil =>
    intro eq
    rw [List.append_nil] at eq
    subst seen
    rfl
  | cons x rest ih =>
    intro eq
    rw [List.length_cons, forRange, advance seen x rest eq]
    have next := ih (seen ++ [x]) (by simpa using eq)
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc] at next
    exact next

end Blood.Prove.Source.Typed.Control
