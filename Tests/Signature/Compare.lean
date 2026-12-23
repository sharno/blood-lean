import Tests.Signature.Trees
import Tests.Overlap.Equality
import Blood.Compiler.Signature.Code.Compare

namespace Blood.Compiler.Signature.Tests
open Surface.Tests Code
open Overlap (Key)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem starts_source : Surface.parse (excerpt ceiling 3 7) = some starts.erase := by
  decide +kernel

theorem stepsEq_source : Surface.parse (excerpt source 3 7) = some stepsEq.erase := by
  rw [read_range 3 7 (by decide)]
  decide +kernel

theorem compareN_source : Surface.parse (excerpt source 9 20) = some compareN.erase := by
  rw [read_range 9 20 (by decide)]
  decide +kernel

theorem stepsCmp_source : Surface.parse (excerpt source 22 29) = some stepsCmp.erase := by
  rw [read_range 22 29 (by decide)]
  decide +kernel

theorem prefixEq_source : Surface.parse (excerpt source 31 33) = some prefixEq.erase := by
  rw [read_range 31 33 (by decide)]
  decide +kernel

theorem prefixBefore_source : Surface.parse (excerpt source 35 42) = some prefixBefore.erase := by
  rw [read_range 35 42 (by decide)]
  decide +kernel

theorem covers_source : Surface.parse (excerpt source 45 49) = some covers.erase := by
  rw [read_range 45 49 (by decide)]
  decide +kernel

theorem before_source : Surface.parse (excerpt source 52 60) = some before.erase := by
  rw [read_range 52 60 (by decide)]
  decide +kernel

theorem pathCmp_source : Surface.parse (excerpt source 62 65) = some pathCmp.erase := by
  rw [read_range 62 65 (by decide)]
  decide +kernel

theorem pathEq_source : Surface.parse (excerpt source 67 69) = some pathEq.erase := by
  rw [read_range 67 69 (by decide)]
  decide +kernel

theorem subsumes_source : Surface.parse (excerpt source 241 246) = some subsumes.erase := by
  rw [read_range 241 246 (by decide)]
  decide +kernel

/-- Reuse the checked source method also used by CFG and BIR overlap. -/
def eqStep (x y : Key) :=
  Overlap.Source.equality.checked (excerpt Overlap.Tests.facts 10 20)
    (Overlap.Source.meaning Overlap.Source.empty) (x, y, ())

theorem eqStep_ok : Exact eqStep := Overlap.Tests.key_equality

end Blood.Compiler.Signature.Tests
