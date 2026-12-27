import Blood.Compiler.Infer.Unify.Probe.Code
import Tests.Surface

namespace Blood.Compiler.Infer.Tests
open Unify

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

/-- Complete diagnostic wrapper on lines 443–446 of check/types/infer.blood. -/
def readText := include_str "../../../bridge/upstream/infer_same_read.blood"

/-- The scalar procedure on lines 448–476. -/
def readAtText := include_str "../../../bridge/upstream/infer_same_read_at.blood"

/-- The vector traversal on lines 478–480. -/
def readAllText := include_str "../../../bridge/upstream/infer_same_read_all_at.blood"

theorem read_source : Surface.parse readText = some Probe.outer.erase := by decide +kernel

theorem read_all_source : Surface.parse readAllText = some Probe.vector.erase := by decide +kernel

theorem read_at_source : Surface.parse readAtText = some Probe.scalar.erase := by decide +kernel

/-- A failed visit must never insert a pair. Reject a change that
drops this condition even if the modified source still parses. -/
private def recordFailure := Surface.Tests.excerpt readAtText 1 26 ++
  "    if memoize { let _ = seen.solved.insert(pair) }\n" ++ Surface.Tests.excerpt readAtText 28 29

example : (Surface.parse recordFailure).isSome = true ∧
    Surface.parse recordFailure ≠ some Probe.scalar.erase := by decide +kernel

/-- The empty vector must succeed. This also checks the range fallback. -/
private def failEmpty := Surface.Tests.excerpt readAllText 1 1 ++
  "    xs.len() == ys.len() && (for i in 0..xs.len() { if !infer_same_read_at(" ++
  "mut inf, types, sigs, mut seen, xs[i], ys[i], budget) { break false } } else { false })\n}\n"

example : (Surface.parse failEmpty).isSome = true ∧
    Surface.parse failEmpty ≠ some Probe.vector.erase := by decide +kernel

end Blood.Compiler.Infer.Tests
