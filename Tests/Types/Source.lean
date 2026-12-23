import Tests.Surface
import Blood.Compiler.Types.Program.Dispatch

namespace Blood.Compiler.Types.Tests
open Surface.Tests
open Prove.Source.Typed (Function)

set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

/-- Lines 128–194 of compiler/ir/ty.blood. -/
def rawstep := include_str "../../bridge/upstream/type_step.blood"

/-- Lines 565–631 of compiler/ir/ty.blood. -/
def rawchildren := include_str "../../bridge/upstream/type_children.blood"

/-- Lines 19–34 of compiler/check/types/infer.blood. -/
def rawrel := include_str "../../bridge/upstream/type_rel.blood"

/-- Lines 18–27 of compiler/ir/ty.blood. -/
def rawbuiltin := include_str "../../bridge/upstream/type_builtin.blood"

theorem absent_source :
    Surface.parse (excerpt rawstep 2 2) = some Program.absent.erase := by
  decide +kernel

theorem kid_source :
    Surface.parse (excerpt rawstep 7 17) = some Program.kid.erase := by
  decide +kernel

theorem binders_source :
    Surface.parse (excerpt rawstep 20 24) = some Program.binders.erase := by
  decide +kernel

theorem leaf_source :
    Surface.parse (excerpt rawstep 28 30) = some Program.leaf.erase := by
  decide +kernel

theorem convention_source :
    Surface.parse (excerpt rawbuiltin 4 10) = some Program.convention.erase := by
  decide +kernel

theorem fromBinder_source :
    Surface.parse (excerpt rawrel 11 16) = some Program.fromBinder.erase := by
  decide +kernel

theorem viewRule_source :
    Surface.parse (excerpt rawrel 3 9) = some Program.viewRule.erase := by
  decide +kernel

theorem compare_source :
    Surface.parse (excerpt rawstep 41 67) = some Program.compare.erase := by
  decide +kernel

end Blood.Compiler.Types.Tests
