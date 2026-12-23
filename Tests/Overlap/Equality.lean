import Tests.PlaceSource
import Blood.Compiler.Overlap.Source.Equality

namespace Blood.Compiler.Overlap.Tests
open Blood.Surface.Tests
open Blood.Compiler.Overlap.Source

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

theorem eq_source : Source.equality.reader (excerpt facts 10 20) = some Source.equality.erase := by
  decide +kernel

theorem split_source : splitStep.reader (excerpt source 35 41) = some splitStep.erase := by
  decide +kernel

/-- The Eq method has no imported calls and implements key equality. -/
theorem key_equality (x y : Key) :
    Source.equality.checked (excerpt facts 10 20) (meaning empty) (x, y, ()) =
      some (decide (x = y)) := by
  rw [Prove.Source.Typed.Function.checked_eq eq_source]
  exact equality_correct empty x y

theorem step_disjoint (x y : Key) :
    splitStep.checked (excerpt source 35 41) (meaning empty) (x, y, ()) = some true ↔ Split x y := by
  rw [Prove.Source.Typed.Function.checked_eq split_source]
  change invoke splitStep empty x y = _ ↔ _
  rw [split_correct, Option.some.injEq, disjoint_iff]

end Blood.Compiler.Overlap.Tests
