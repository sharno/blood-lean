import Tests.Signature.Trees
import Blood.Compiler.Own.Flow.Program.Params

namespace Blood.Compiler.Own.Flow.Tests
open Overlap (Key)
open Surface.Tests
open Prove.Source.Typed.Control (Routine)

set_option maxRecDepth 65536
set_option maxHeartbeats 7000000

/-- Lines 69–112 of compiler/own/flow/slots.blood. -/
def slots := include_str "../../bridge/upstream/flow_slots.blood"

/-- Lines 107–154 of compiler/own/flow/sources.blood. -/
def sources := include_str "../../bridge/upstream/flow_sources.blood"

/-- Lines 270–289 of compiler/own/flow.blood. -/
def formals := include_str "../../bridge/upstream/flow_formals.blood"

/-- Lines 454–464 of compiler/own/types.blood. -/
def handles := include_str "../../bridge/upstream/flow_handles.blood"

/-- Lines 421–425 of compiler/own/types/queries.blood. -/
def queries := include_str "../../bridge/upstream/flow_queries.blood"

theorem root_source :
    Surface.parse (excerpt slots 5 5) = some Program.root.erase := by
  decide +kernel

theorem child_source :
    Surface.parse (excerpt slots 14 16) = some Program.child.erase := by
  decide +kernel

theorem extend_source :
    Surface.parse (excerpt slots 17 23) = some Program.extend.erase := by
  decide +kernel

theorem extendFrom_source :
    Surface.parse (excerpt slots 24 30) = some Program.extendFrom.erase := by
  decide +kernel

theorem extendCatch_source :
    Surface.parse (excerpt slots 37 44) = some Program.extendCatch.erase := by
  decide +kernel

theorem isRef_source :
    Surface.parse (excerpt handles 4 6) = some Program.isRef.erase := by
  decide +kernel

theorem pathHandle_source :
    Surface.parse (excerpt queries 2 5) = some Program.pathHandle.erase := by
  decide +kernel

theorem behind_source :
    Surface.parse (excerpt sources 2 9) = some (Program.ancestors .reference).erase := by
  decide +kernel

theorem view_source :
    Surface.parse (excerpt sources 11 18) = some (Program.ancestors .view).erase := by
  decide +kernel

theorem locate_source :
    Surface.parse (excerpt formals 2 6) = some Program.locate.erase := by
  decide +kernel

theorem value_source :
    Surface.parse (excerpt formals 10 13) = some (Program.via .value).erase := by
  decide +kernel

theorem slot_source :
    Surface.parse (excerpt formals 17 20) = some (Program.via .slot).erase := by
  decide +kernel

theorem held_source :
    Surface.parse (excerpt Signature.Tests.source 300 302) = some Program.held.erase := by
  rw [Signature.Tests.read_range 300 302 (by decide)]
  decide +kernel

theorem origin_source :
    Surface.parse (excerpt Signature.Tests.source 309 312) = some Program.origin.erase := by
  rw [Signature.Tests.read_range 309 312 (by decide)]
  decide +kernel

end Blood.Compiler.Own.Flow.Tests
