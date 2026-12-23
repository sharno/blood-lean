import Tests.Control
import Tests.Kernel.Inventory
import Tests.BlockOrder
import Tests.BlockSource

namespace Blood.Prove.Kernel
open Blood.Surface.Tests Blood.Surface.Tests.Inventory Blood.Surface
open Numeric.Kernel.Scales

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private def text (s : Site) := excerpt kernel s.first s.last
private def values := sites ++ directSites

-- These seven definitions are loaded in dependency order. The helper
-- from propagate.blood must be visible to check_mul_nowrap.
private def blocks : List Site :=
  [⟨"check_mul_nowrap", 726, 748⟩,
   ⟨"tighten_spans", 395, 475⟩,
   ⟨"tighten_scaled_signed", 526, 555⟩,
   ⟨"tighten_le_scaled_signed", 602, 628⟩,
   ⟨"tighten_scaled_unsigned", 479, 518⟩,
   ⟨"tighten_le_scaled_unsigned", 558, 599⟩,
   ⟨"tighten_scaled", 631, 647⟩]

private theorem grouping : (values ++ blocks).Perm numeric := by decide +kernel

/-- Check actual argument strings of both source interpreters, preserving
multiplicity. The signed product helper comes from another file. -/
theorem complete_text : (module.values ++ module.blocks).Perm
    (productSource :: numeric.map text) := by
  have v : module.values = values.map text := rfl
  have b : module.blocks = productSource :: blocks.map text := rfl
  rw [v, b]
  apply List.perm_middle.trans
  rw [← List.map_append]
  exact (grouping.map text).cons _

/-- The named executable slots, including methods, are exactly the ones
discovered in the file plus the imported helper. -/
theorem names :
    (graphs.map Site.name ++ library.map (fun p => p.header.name)).Perm
      ("signed_mul_span" :: ordered.map Site.name) := by
  have orderedNames := exact_sites.map Site.name
  rw [List.map_append] at orderedNames
  apply List.Perm.trans _ (orderedNames.symm.cons "signed_mul_span")
  decide +kernel

example : locations "/// fn ghost() {}\nfn f() { if x { y } }\n" =
    some [⟨"f", 2, 2⟩] := by decide +kernel
example : locations "fn f() {\n x\n}" [1] = none := by decide +kernel
example : locations "fn f() { } fn g() {" = none := by decide +kernel
example : locations "fn f() { if b { 2 } }\nfn g() { 4 }" [1] =
    some [⟨"f", 1, 1⟩, ⟨"g", 2, 2⟩] := by decide +kernel

/-- Collect all checked source bodies. The comparator and unordered
method are checked within their shared Ord implementation. -/
theorem complete :
    locations kernel cuts = some ordered ∧ ordered.Perm (graphs ++ numeric) ∧
    (module.values ++ module.blocks).Perm (productSource :: numeric.map text) ∧
    module.load = some library ∧ Numeric.Preserves library ∧
    parse (excerpt kernel 7 32) =
      some (Blocks.Between.program.declaration "dom_between_with") ∧
    parseImpl (excerpt kernel 39 42) = some Blocks.Order.implementation ∧
    parse (excerpt kernel 45 53) = some (Blocks.Order.program.declaration "sort_rpo") :=
  ⟨all_located, exact_sites, complete_text, exact_library, preserves,
    Blocks.Tests.between_source, Blocks.Tests.methods, Blocks.Tests.sort_source⟩

end Blood.Prove.Kernel
