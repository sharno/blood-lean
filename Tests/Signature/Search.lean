import Tests.Signature.Library
import Blood.Compiler.Signature.Code.Search

namespace Blood.Compiler.Signature.Tests
open Surface.Tests Code
open Overlap (Key)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem lower_source : Surface.parse (excerpt source 72 80) = some Code.lower.erase := by
  rw [read_range 72 80 (by decide)]
  decide +kernel

theorem lowerPrefix_source : Surface.parse (excerpt source 83 92) = some Code.lowerPrefix.erase := by
  rw [read_range 83 92 (by decide)]
  decide +kernel

theorem contains_source : Surface.parse (excerpt source 132 135) = some Code.contains.erase := by
  rw [read_range 132 135 (by decide)]
  decide +kernel

theorem subsumed_source : Surface.parse (excerpt source 127 130) = some Code.subsumed.erase := by
  rw [read_range 127 130 (by decide)]
  decide +kernel

end Blood.Compiler.Signature.Tests
