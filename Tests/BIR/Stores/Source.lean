import Blood.Compiler.BIR.Stores.Code
import Tests.Surface

namespace Blood.Compiler.BIR.Stores.Tests
open Surface.Tests (excerpt)
open Program

set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

/-- Lines 1074–1088 of compiler/bir/types.blood. -/
def types := include_str "../../../bridge/upstream/bir_place_ty.blood"

/-- Error helper at line 96 of compiler/prove/verify_bir_own.blood. -/
def diagnostic := include_str "../../../bridge/upstream/bir_own_fail.blood"

/-- Lines 581, 2683–2685 and 10418–10424 of the ownership verifier. -/
def verifier := include_str "../../../bridge/upstream/bir_store_guard.blood"

theorem proj_source : Surface.parse (excerpt types 1 6) = some proj.erase := by decide +kernel

theorem place_source : Surface.parse (excerpt types 11 15) = some place.erase := by decide +kernel

theorem failure_source : Surface.parse diagnostic = some failure.erase := by decide +kernel

theorem linear_source : Surface.parse (excerpt verifier 1 1) = some linear.erase := by decide +kernel

theorem bound_source : Surface.parse (excerpt verifier 2 4) =
    some (bound.declare .priv "own_slot_bound") := by decide +kernel

theorem guard_source : Surface.parseExpr (excerpt verifier 5 11) =
    some guardCode.erase := by decide +kernel

end Blood.Compiler.BIR.Stores.Tests
