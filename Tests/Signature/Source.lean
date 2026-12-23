import Tests.Surface

namespace Blood.Compiler.Signature.Tests
open Surface.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- First 318 lines of compiler/own/sig/paths.blood. -/
def source := include_str "../../bridge/upstream/sig_paths.blood"

/-- Lines 111–125 of compiler/own/sig/ceiling.blood. -/
def ceiling := include_str "../../bridge/upstream/sig_prefix.blood"

/-- Parse exactly one declaration using the independent scanner's extent. -/
def read (text : String) (site : Surface.Site) : Option Surface.Function :=
  Surface.parse (excerpt text site.first site.last)

/-- Locations are independent of the typed translations. -/
def pathSites : List Surface.Site :=
  [⟨"sg_steps_eq", 3, 7⟩, ⟨"steps_cmp_prefix", 9, 20⟩, ⟨"sg_steps_cmp", 22, 29⟩,
    ⟨"sg_steps_prefix_eq", 31, 33⟩, ⟨"sg_steps_prefix_before", 35, 42⟩, ⟨"sg_covers", 45, 49⟩,
    ⟨"sg_path_before", 52, 60⟩, ⟨"sg_path_cmp", 62, 65⟩, ⟨"sg_path_eq", 67, 69⟩,
    ⟨"sg_lower_bound", 72, 80⟩, ⟨"sg_lower_bound_prefix", 83, 92⟩, ⟨"sg_path_subsumed_at", 95, 125⟩,
    ⟨"sg_path_subsumed", 127, 130⟩, ⟨"sg_path_contains", 132, 135⟩, ⟨"sg_path_insert_at", 139, 142⟩,
    ⟨"sg_canonicalize_paths", 145, 164⟩, ⟨"sg_canonicalize_storage", 170, 195⟩, ⟨"sg_note", 198, 198⟩,
    ⟨"sg_note_change", 202, 202⟩, ⟨"sg_note_in", 203, 239⟩, ⟨"sg_subsumes", 241, 246⟩,
    ⟨"sg_note_sources", 258, 280⟩, ⟨"sg_note_source", 282, 286⟩, ⟨"sg_sort_source", 288, 296⟩,
    ⟨"sg_param_held", 300, 302⟩, ⟨"sg_param_source", 309, 312⟩, ⟨"sg_param_sources", 314, 318⟩]

theorem inventory : Surface.locations source = some pathSites := by decide +kernel

theorem helpers : Surface.locations ceiling =
    some [⟨"sg_steps_prefix", 3, 7⟩, ⟨"sg_source_covers", 9, 15⟩] := by decide +kernel

end Blood.Compiler.Signature.Tests
