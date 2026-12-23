import Tests.Flow.Source
import Blood.Compiler.Own.Vacancies.Program.Join

namespace Blood.Compiler.Own.Vacancies.Tests
open Surface.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

/-- Lines 113–166 of compiler/own/flow/solve.blood. -/
def solve := include_str "../../bridge/upstream/flow_join.blood"

/-- Lines 155–179 of compiler/own/flow/step.blood. -/
def transfer := include_str "../../bridge/upstream/flow_refill.blood"

theorem same_source :
    Surface.parse (excerpt solve 1 3) = some Program.same.erase := by decide +kernel

theorem slot_source :
    Surface.parse (excerpt solve 5 7) = some Program.slot.erase := by decide +kernel

theorem path_source :
    Surface.parse (excerpt Flow.Tests.slots 2 4) = some Program.path.erase := by decide +kernel

theorem indices_source :
    Surface.parse (excerpt transfer 1 7) = some Program.indices.erase := by decide +kernel

theorem refill_source :
    Surface.parse (excerpt transfer 10 25) = some Program.refill.erase := by decide +kernel

theorem join_source :
    Surface.parse (excerpt solve 12 54) = some Program.join.erase := by decide +kernel

end Blood.Compiler.Own.Vacancies.Tests
