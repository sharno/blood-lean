import Tests.Surface
import Blood.Compiler.Infer.Unify.Step.Code

namespace Blood.Compiler.Infer.Tests
open Unify

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

/-- Lines 507–542 of the pinned compiler/check/types/infer.blood. -/
def unifyGoText := include_str "../../../bridge/upstream/infer_unify_go.blood"

theorem unify_go_source : Surface.parse unifyGoText =
    some (Step.code.declare .priv "infer_unify_go" Step.passing) := by
  decide +kernel

/-- A valid but incorrect edit would memoize reads in place of exact
comparisons. The check must reject it even on a reflexive input. -/
private def changedPolicy := Surface.Tests.excerpt unifyGoText 1 29 ++
  "\n            let memoize = rel is Rel.Read && infer_memoize_pair(mut seen)\n" ++
  Surface.Tests.excerpt unifyGoText 31 36

example : (Surface.parse changedPolicy).isSome = true ∧
    Surface.parse changedPolicy ≠ some (Step.code.declare .priv "infer_unify_go" Step.passing) := by
  decide +kernel

end Blood.Compiler.Infer.Tests
