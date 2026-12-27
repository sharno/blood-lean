import Tests.Surface
import Blood.Compiler.Infer.Unify.Code

namespace Blood.Compiler.Infer.Tests
open Unify.Source

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- Lines 554–561 of compiler/check/types/infer.blood. -/
def unifyText := include_str "../../../bridge/upstream/infer_unify.blood"

theorem unify_source : Surface.parse unifyText =
    some (code.declare .pub "InferTable.unify" passing) := by
  decide +kernel

end Blood.Compiler.Infer.Tests
