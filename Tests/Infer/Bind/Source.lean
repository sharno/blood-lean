import Tests.Surface
import Blood.Compiler.Infer.Bind.Source.Code

namespace Blood.Compiler.Infer.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

/-- The complete definition in compiler/check/types/infer.blood, lines 364–382. -/
def bindText := include_str "../../../bridge/upstream/infer_bind.blood"

theorem bind_source : Surface.parse bindText =
    some (Solver.bindCode.declare .pub "InferTable.bind_var" Solver.passing) := by
  decide +kernel

end Blood.Compiler.Infer.Tests
