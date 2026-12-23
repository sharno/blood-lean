import Tests.Surface

namespace Blood.Compiler.Overlap.Tests
open Blood.Surface Blood.Surface.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

/-- A complete copy of compiler/ir/place_overlap.blood. -/
def source := include_str "../bridge/upstream/place_overlap.blood"

/-- The projection type and its custom Eq instance, compiler/ir/facts.blood 1–21. -/
def facts := include_str "../bridge/upstream/path_step.blood"

/-- All twelve public helpers. -/
def functions : List Site :=
  [⟨"step_disjoint", 35, 41⟩, ⟨"steps_overlap", 44, 52⟩, ⟨"steps_alias", 56, 56⟩,
   ⟨"cfg_step", 60, 68⟩, ⟨"cfg_steps_alias", 72, 81⟩, ⟨"cfg_places_alias", 84, 84⟩,
   ⟨"bir_step", 89, 97⟩, ⟨"hole_step_eq", 109, 109⟩, ⟨"bir_hole_step", 113, 119⟩,
   ⟨"cfg_hole_step", 123, 129⟩, ⟨"bir_steps_alias", 133, 142⟩, ⟨"bir_places_alias", 145, 145⟩]

theorem inventory : locations source = some functions := by decide +kernel

/-- Parse a name and its full declaration. -/
def read (s : Site) := parse (excerpt source s.first s.last)

theorem parsed : (functions.mapM read).map (List.map Function.name) =
    some (functions.map Site.name) := by decide +kernel

theorem equality : (parseMethod (excerpt facts 10 20)).map Function.name = some "eq" := by
  decide +kernel

end Blood.Compiler.Overlap.Tests
