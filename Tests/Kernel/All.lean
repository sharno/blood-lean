import Tests.Kernel.Shift
import Tests.Kernel.Intervals
import Tests.Kernel.Checked
import Tests.Numeric

namespace Blood.Prove.Numeric.Kernel
open Blood.Surface.Tests Signed Unsigned Widths

/-- Extend the library at the next source location. -/
theorem add_linked {current final : Library} {p : Procedure} {text : String}
    {tail : List String}
    (installed : link current text = some (p :: current))
    (more : tail.foldlM link (p :: current) = some final) :
    (text :: tail).foldlM link current = some final := by
  rw [List.foldlM_cons, installed]
  exact more

/-- Check direct callees in the current library using a prior implementation proof. -/
scoped macro "reuse " fact:ident : tactic =>
  `(tactic| refine add_linked (relink $fact (read_range _ _ (by decide)) rfl) ?_)

set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

/-- The mathematical procedures in the order returned by the linker. -/
def verified : Library :=
  [edge, delta, unbias, bias, signedShift, unsignedShift, power, ceil, floor,
   mul, sub, add, wraps, sat, division,
   arithmetic, comparison, hull, intersection, satSub, satAdd,
   unsigned, minimum, maximum, Unsigned.flip]

/-- All source calls execute in the shared environment, in original
declaration order, starting without any supplied procedures. -/
theorem exact_library : build Tests.sources = some verified := by
  unfold build
  reuse flip_link
  reuse maximum_link
  reuse minimum_link
  reuse unsigned_link
  reuse satAdd_link
  reuse satSub_link
  reuse intersection_link
  reuse hull_link
  reuse comparison_link
  reuse arithmetic_link
  reuse division_link
  reuse sat_link
  reuse wraps_link
  reuse add_link
  reuse sub_link
  reuse mul_link
  reuse floor_link
  reuse ceil_link
  reuse power_link
  reuse unsignedShift_link
  reuse signedShift_link
  reuse bias_link
  reuse unbias_link
  reuse delta_link
  reuse edge_link
  rfl

/-- The mathematical implementations return an outer result in every case.
Their types can still express a checked failure inside that result. -/
theorem total : Total verified := by
  simp only [Total, verified, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  repeat' first | constructor | intro args; rfl

/-- A single statement for every supported entry point. It covers all
input frames, including ones outside the interval invariants. -/
theorem returns {h : Header} (known : h ∈ verified.map Procedure.header)
    (args : Frame h.params) : ∃ value, execute Tests.sources h args = some value :=
  execute_total exact_library total known args

end Blood.Prove.Numeric.Kernel

namespace Blood.Prove.Numeric.Tests
open Blood.Surface.Tests

/-- Every selected declaration links from the empty library in source order. -/
theorem linked : (build sources).map (fun fs => fs.reverse.map (·.header.name)) =
    some (sites.map (·.name)) := by
  rw [Kernel.exact_library]
  rfl

end Blood.Prove.Numeric.Tests
