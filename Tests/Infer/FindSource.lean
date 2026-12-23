import Blood.Compiler.Infer.Find.Code
import Tests.Surface

namespace Blood.Compiler.Infer.Tests
open Surface.Tests (excerpt)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-- The lookup functions at lines 198–269 of compiler/check/types/infer.blood. -/
def lookup := include_str "../../bridge/upstream/infer_find.blood"

theorem ty_source : Surface.parse (excerpt lookup 1 1) = some Program.tyOf.erase := by
  decide +kernel

theorem find_source : Surface.parse (excerpt lookup 8 38) = some Program.find.erase := by
  decide +kernel

theorem origin_source : Surface.parse (excerpt lookup 41 43) = some Program.originOf.erase := by
  decide +kernel

end Blood.Compiler.Infer.Tests
