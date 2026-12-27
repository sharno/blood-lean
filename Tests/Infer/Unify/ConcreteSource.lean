import Blood.Compiler.Infer.Unify.Concrete.Code
import Tests.Surface

namespace Blood.Compiler.Infer.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

/-- The entire concrete comparator in compiler/check/types/infer.blood, lines 490–508. -/
def concreteText := include_str "../../../bridge/upstream/infer_unify_concrete.blood"

theorem concrete_source : Surface.parse concreteText =
    some (Unify.Concrete.code.declare .priv "infer_unify_concrete" Unify.Step.passing) := by
  decide +kernel

/-- A plausible edit that loses the relation in the view arm must
fail the source check even for a caller that only uses Exact. -/
private def changedView := Surface.Tests.excerpt concreteText 1 9 ++
  "        blood.TyNode.View { elem: e1 } => if nb is blood.TyNode.View { elem: e2 } { " ++
  "infer_unify_go(mut inf, types, sigs, mut seen, e1, e2, Rel.Exact)? } else { fail bad }\n" ++
  Surface.Tests.excerpt concreteText 11 19

example : (Surface.parse changedView).isSome = true ∧
    Surface.parse changedView ≠
      some (Unify.Concrete.code.declare .priv "infer_unify_concrete" Unify.Step.passing) := by
  decide +kernel

end Blood.Compiler.Infer.Tests
