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

-- The imported unsigned arithmetic functions are linked after the
-- comparison helpers and before the two scaled bounds that use them.
private def comparisons : List Site :=
  [⟨"check_mul_nowrap", 736, 758⟩,
   ⟨"tighten_ordered_delta", 427, 455⟩, ⟨"tighten_spans", 459, 480⟩]

private def scaled : List Site :=
  [⟨"scaled_floor_u", 483, 493⟩, ⟨"scaled_top_u", 496, 505⟩,
   ⟨"tighten_scaled_signed", 542, 569⟩,
   ⟨"tighten_le_scaled_signed", 607, 638⟩,
   ⟨"tighten_scaled_unsigned", 509, 534⟩,
   ⟨"tighten_le_scaled_unsigned", 572, 604⟩,
   ⟨"tighten_scaled", 641, 657⟩]

private def blocks := comparisons ++ scaled
private def subtraction := excerpt affine 7 19
private def addition := excerpt affine 22 25

private theorem grouping : (values ++ blocks).Perm numeric := by decide +kernel

/-- Check actual argument strings of both source interpreters, preserving
multiplicity and the three imported helpers. -/
theorem complete_text : (module.values ++ module.blocks).Perm
    (productSource :: subtraction :: addition :: numeric.map text) := by
  have v : module.values = values.map text := rfl
  have b : module.blocks = productSource ::
      (comparisons.map text ++ subtraction :: addition :: scaled.map text) := rfl
  rw [v, b]
  apply List.perm_middle.trans
  apply List.Perm.cons
  rw [← List.append_assoc]
  apply List.perm_middle.trans
  apply List.Perm.cons
  apply List.perm_middle.trans
  apply List.Perm.cons
  rw [List.append_assoc, ← List.map_append, ← List.map_append]
  exact grouping.map text

/-- The named executable slots, including methods, are exactly the ones
discovered in the file plus the three imports. -/
theorem names :
    (graphs.map Site.name ++ library.map (fun p => p.header.name)).Perm
      ("signed_mul_span" :: "affine_u_mul_sub_exact" :: "affine_u_mul_add_exact" :: ordered.map Site.name) := by
  have orderedNames := exact_sites.map Site.name
  rw [List.map_append] at orderedNames
  apply List.Perm.trans _ (((orderedNames.symm.cons "affine_u_mul_add_exact").cons
    "affine_u_mul_sub_exact").cons "signed_mul_span")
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
    (module.values ++ module.blocks).Perm (productSource :: subtraction :: addition :: numeric.map text) ∧
    module.load = some library ∧ Numeric.Preserves library ∧
    parse (excerpt kernel 7 32) =
      some (Blocks.Between.program.declaration "dom_between_with") ∧
    parseImpl (excerpt kernel 39 42) = some Blocks.Order.implementation ∧
    parse (excerpt kernel 45 53) = some (Blocks.Order.program.declaration "sort_rpo") :=
  ⟨all_located, exact_sites, complete_text, exact_library, preserves,
    Blocks.Tests.between_source, Blocks.Tests.methods, Blocks.Tests.sort_source⟩

end Blood.Prove.Kernel
