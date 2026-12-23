import Blood.Compiler.Infer.Trail.Code
import Tests.Surface

namespace Blood.Compiler.Infer.Tests
open Surface.Tests (excerpt)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The five functions at lines 151–183 of compiler/check/types/infer.blood. -/
def trail := include_str "../../bridge/upstream/infer_trail.blood"

theorem create_source : Surface.parse (excerpt trail 1 1) = some Program.create.erase := by
  decide +kernel

theorem mark_source : Surface.parse (excerpt trail 4 7) = some Program.mark.erase := by
  decide +kernel

theorem set_source : Surface.parse (excerpt trail 11 14) = some Program.setSlot.erase := by
  decide +kernel

theorem close_source : Surface.parse (excerpt trail 18 21) = some Program.close.erase := by
  decide +kernel

theorem rollback_source : Surface.parse (excerpt trail 24 33) = some Program.rollback.erase := by
  decide +kernel

end Blood.Compiler.Infer.Tests
