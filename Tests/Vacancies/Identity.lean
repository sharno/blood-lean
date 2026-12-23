import Tests.Vacancies.Linked
import Blood.Compiler.Own.Vacancies.Denote

namespace Blood.Compiler.Own.Vacancies.Tests

variable {e : Export} {m : List ValueId} {p q : Nat} {a b : Binding} {k : Key} {s : Slot}

/-- Check the full result (including consumption of the only witness)
against a comparison of the original places with value names substituted. -/
theorem after_take (ok : e.Checked) (fits : ∀ v ∈ e.bindings, v.place.steps.length < 2^64)
    (ra : e.bindings[p]? = some a) (rb : e.bindings[q]? = some b)
    (left : Program.lookup e.bindings e.mapping m p = some k.slot)
    (indexed : k.slot.indices ≠ [])
    (right : Program.lookup e.bindings e.mapping m q = some s) :
    fill e.bindings e.mapping m q (take [] k) = some (true, []) ↔
      a.place.root = b.place.root ∧ number m a.place.steps = number m b.place.steps := by
  have small : (take [] k).length < 2^64 := by
    have h : (take [] k).length ≤ 1 := transfer_length [] (.remove k)
    omega
  rw [fill_exact fits right _ small, Option.some.injEq, single_refill indexed, eq_comm]
  exact slot_identity ok ra rb left right

/-- Two distinct site valuations can witness one refill. -/
theorem after_take_denotes (ok : e.Checked) (fits : ∀ v ∈ e.bindings, v.place.steps.length < 2^64)
    (ra : e.bindings[p]? = some a) (rb : e.bindings[q]? = some b)
    (left : Program.lookup e.bindings e.mapping m p = some k.slot)
    (indexed : k.slot.indices ≠ [])
    (right : Program.lookup e.bindings e.mapping m q = some s)
    {ρ : ValueId → Nat} {l r : Indices} (validL : Consistent m ρ l a.place.steps)
    (validR : Consistent m ρ r b.place.steps)
    (yes : fill e.bindings e.mapping m q (take [] k) = some (true, [])) :
    a.place.root = b.place.root ∧
      a.place.steps.map (Step.denote l) = b.place.steps.map (Step.denote r) := by
  have eq := (after_take ok fits ra rb left indexed right).mp yes
  obtain rfl := (slot_identity ok ra rb left right).mpr eq
  exact same_location ok ra rb left right validL validR

end Blood.Compiler.Own.Vacancies.Tests
