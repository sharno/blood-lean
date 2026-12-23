import Tests.Surface
import Blood.Compiler.Infer.Occurs.Source.Code

namespace Blood.Compiler.Infer.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

/-- The complete definition in compiler/check/types/infer.blood, lines 274–310. -/
def occursText := include_str "../../../bridge/upstream/infer_occurs.blood"

theorem occurs_source : Surface.parse occursText = some Occurs.Source.occurs.erase := by
  decide +kernel

end Blood.Compiler.Infer.Tests
