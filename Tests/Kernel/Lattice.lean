import Tests.Kernel.Unsigned

namespace Blood.Prove.Numeric.Kernel.Unsigned
open Blood.Surface.Tests Interval

set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

private def spans := [("a", Kind.span), ("b", Kind.span)]

/-- The intersection on actual word inputs. -/
def intersection : Procedure :=
  ⟨⟨"uspan_meet", spans, .maybe .span⟩, fun f =>
    some ((meet f.1.math f.2.1.math).map USpan.pack)⟩

/-- The hull on actual word inputs. -/
def hull : Procedure :=
  ⟨⟨"uspan_join", spans, .span⟩, fun f =>
    some (USpan.pack (join f.1.math f.2.1.math))⟩

-- These intermediate conditionals produce machine words before the
-- surrounding expression constructs a record.
theorem select {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if decide p then some x else some y) = some (if p then x else y) := by
  simp only [decide_eq_true_eq]
  split <;> rfl

private def meetBody (a b : USpan) : Option (Option USpan) :=
  (if decide (a.lo > b.lo) then some a.lo else some b.lo).bind fun lo =>
  (if decide (a.hi < b.hi) then some a.hi else some b.hi).bind fun hi =>
  if decide (lo > hi) then some none else some (some ⟨lo, hi⟩)

private theorem meetBody_eq (a b : USpan) :
    meetBody a b = some ((meet a.math b.math).map USpan.pack) := by
  simp only [meetBody, select, Option.bind_some]
  simp only [meet, range, USpan.math,
    gt_iff_lt, UInt64.lt_iff_toNat_lt]
  by_cases lo : b.lo.toNat < a.lo.toNat <;> by_cases hi : a.hi.toNat < b.hi.toNat <;>
    simp [lo, hi] <;> split <;> simp [USpan.pack]

theorem intersection_link : link scalar (excerpt kernel 107 111) =
    some (intersection :: scalar) := by
  refine install (fun f => meetBody f.1 f.2.1) (by rw [read, read_range 107 111 (by decide)]; rfl) ?_
  exact fun _ => meetBody_eq ..

private def joinBody (a b : USpan) : Option USpan :=
  (if decide (a.lo < b.lo) then some a.lo else some b.lo).bind fun lo =>
  (if decide (a.hi > b.hi) then some a.hi else some b.hi).bind fun hi =>
    some ⟨lo, hi⟩

theorem hull_link : link (intersection :: scalar) (excerpt kernel 114 116) =
    some (hull :: intersection :: scalar) := by
  refine install (fun f => joinBody f.1 f.2.1) (by rw [read, read_range 114 116 (by decide)]; rfl) ?_
  rintro ⟨a, b, _⟩
  simp only [hull, joinBody, select, Option.bind_some]
  simp only [join, USpan.math, gt_iff_lt, UInt64.lt_iff_toNat_lt]
  by_cases lo : a.lo.toNat < b.lo.toNat <;> by_cases hi : b.hi.toNat < a.hi.toNat <;>
    simp [lo, hi, USpan.pack]

/-- Inputs in dependency order for the comparison transfer. -/
def lattice := hull :: intersection :: scalar

end Blood.Prove.Numeric.Kernel.Unsigned
