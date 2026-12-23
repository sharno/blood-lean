import Tests.Infer.Union.Kind
import Blood.Compiler.Infer.Union.Code

namespace Blood.Compiler.Infer.Tests
open Surface.Tests (excerpt)

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem union_source : Surface.parse (excerpt unionText 14 46) =
    some (Rule.unionCode.declare .pub "InferTable.union_vars" Rule.passing) := by
  decide +kernel

end Blood.Compiler.Infer.Tests
