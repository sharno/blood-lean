import Tests.Kernel.Rounding

namespace Blood.Prove.Numeric.Kernel.Signed
open Blood.Surface.Tests Witness

set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

/-- The edge constructor depends on both arithmetic checks. -/
def edge : Procedure :=
  ⟨⟨"edge_weight", [("off_b", .sint), ("off_a", .sint), ("bound", .bound)], .maybe .sint⟩,
    fun f => some (edgeWeight f.1 f.2.1 f.2.2.1)⟩

/-- Dependencies in the order expected by the linker. -/
def dependencies := ceil :: floor :: mul :: basic

private theorem unpack_add (v : Option Int64) :
    v.elim (some none) (fun x => some (checkedAdd x (-1))) =
    some (v.bind fun x => checkedAdd x (-1)) := by
  cases v <;> rfl

private theorem unpack_keep (v : Option Int64) :
    v.elim (some none) (fun x => some (some x)) =
    some (v.bind some) := by
  cases v <;> rfl

theorem edge_link : link dependencies (excerpt kernel 377 383) = some (edge :: dependencies) := by
  apply link_eq
  rw [read, read_range 377 383 (by decide)]
  change some _ = _
  apply congrArg some
  funext ⟨b, a, kind, _⟩
  cases kind with
  | strict => exact unpack_add (checkedSub b a)
  | inclusive => exact unpack_keep (checkedSub b a)

/-- All the signed declarations in this group, in original file order.
The edge constructor is later in the file. -/
def declarations :=
  [excerpt kernel 187 187, excerpt kernel 188 188, excerpt kernel 189 189,
   excerpt kernel 190 190, excerpt kernel 193 201, excerpt kernel 204 209,
   excerpt kernel 212 217, excerpt kernel 377 383]

/-- Equality of executable libraries. Every call resolves to the earlier
source implementation. The result covers every input, including overflow,
invalid divisors and failure to form an edge. -/
theorem exact_library : build declarations = some (edge :: dependencies) := by
  simp only [build, declarations, List.foldlM_cons, List.foldlM_nil, sat_link, wraps_link,
    add_link, sub_link, Option.bind_eq_bind, Option.bind_some]
  change (link basic (excerpt kernel 193 201)).bind _ = _
  simp only [mul_link, floor_link, ceil_link, Option.bind_some]
  exact edge_link

end Blood.Prove.Numeric.Kernel.Signed
