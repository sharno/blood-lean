import Tests.Surface
import Blood.Compiler.Infer.Union.Join

namespace Blood.Compiler.Infer.Tests
open Surface.Tests (excerpt)
open Prove.Source.Typed.Control (Routine)

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- Lines 316–361 of the pinned compiler/check/types/infer.blood. -/
def unionText := include_str "../../../bridge/upstream/infer_union.blood"

theorem kind_source : Surface.parse (excerpt unionText 1 9) = some Rule.joinCode.erase := by
  decide +kernel

/-- Return a matched optional result, distinct from failing to run. -/
def join : Rule.Join := fun p c =>
  Rule.joinCode.checked (excerpt unionText 1 9) Rule.isolated 0 (p, c, ())

theorem join_eq (p c : Constraint) : join p c = some (p.join c) := by
  rw [join, Routine.checked_eq (fn := Rule.joinCode) kind_source]
  exact Rule.join_exact p c

theorem join_families (p c : Constraint) :
    (∃ k, join p c = some (some k)) ↔ ∃ f, p.allows f ∧ c.allows f := by
  simp only [join_eq, Option.some.injEq, Constraint.compatible]

end Blood.Compiler.Infer.Tests
