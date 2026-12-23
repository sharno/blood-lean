import Tests.Infer.Find
import Blood.Compiler.Infer.Resolve.Code

namespace Blood.Compiler.Infer.Tests
open Surface.Tests (excerpt)

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

theorem resolve_source : Surface.parse (excerpt lookup 49 72) = some Program.resolveCode.erase := by
  decide +kernel

end Blood.Compiler.Infer.Tests
