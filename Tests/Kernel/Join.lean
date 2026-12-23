import Tests.Kernel.Translation
import Blood.Prove.Stamped.Join
import Blood.Prove.Stamped.Point

namespace Blood.Prove.Numeric.Kernel.Tagged
open Blood.Surface.Tests Stamped

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

/-- Extract an exact signed point. -/
def constant : Procedure :=
  ⟨⟨"span_point", [("span", .tagged)], .maybe .sint⟩, fun f => some (point f.1)⟩

/-- Combine two spans with an explicit check for compatible types. -/
def hull : Procedure :=
  ⟨⟨"join_span", [("a", .tagged), ("b", .tagged)], .maybe .tagged⟩,
    fun f => some (joinSpan f.1 f.2.1)⟩

private def pointBody : Span → Option (Option Int64)
  | .unsigned _ lo hi =>
    (if decide (lo = hi) then some (decide (lo ≤ Int64.maxValue.toUInt64)) else some false).bind
      fun ok => if ok then some (some lo.toInt64) else some none
  | .signed _ lo hi =>
    if decide (lo = hi) then some (some lo) else some none
  | .float32 .. | .float64 .. => some none

theorem constant_link : link [] (excerpt kernel 302 308) = some [constant] := by
  refine install (fun f => pointBody f.1) ?_ ?_
  · rw [read, read_range 302 308 (by decide)]
    refine function_eq (by decide +kernel) ?_
    rintro ⟨s, _⟩
    cases s <;> kernel_rfl
  · rintro ⟨s, _⟩
    cases s with
    | unsigned =>
      simp only [pointBody, constant, point, and_then]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      split <;> rfl
    | signed =>
      simp only [pointBody, constant, point, decide_eq_true_eq]
      split <;> rfl
    | float32 | float64 => rfl

private def pairValues {α β : Type} (x : Option α) (y : Option β) : Option (α × β) :=
  do return (← x, ← y)

/-- Assemble the typed argument frame before constructing a three-field
record. A missing field value fails the entire literal. -/
def buildTriple {α β γ δ : Type} (make : α → β → γ → δ)
    (a : Option α) (b : Option β) (c : Option γ) : Option δ :=
  (pairValues a (pairValues b (pairValues c (some ())))).map fun f =>
    make f.1 f.2.1 f.2.2.1

private def joinBody : Span → Span → Option (Option Span)
  | .unsigned w l h, .unsigned v a b =>
    let u := USpan.pack (Interval.join (USpan.mk l h).math (USpan.mk a b).math)
    (buildTriple Span.unsigned (if decide (w > v) then some w else some v)
      (some u.lo) (some u.hi)).bind fun result => some (some result)
  | .signed w l h, .signed v a b =>
    (buildTriple Span.signed (if decide (w > v) then some w else some v)
      (if decide (l < a) then some l else some a)
      (if decide (h > b) then some h else some b)).bind fun result => some (some result)
  | _, _ => some none

theorem hull_link : link [Unsigned.hull] (excerpt kernel 335 345) =
    some [hull, Unsigned.hull] := by
  refine install (fun f => joinBody f.1 f.2.1) ?_ ?_
  · rw [read, read_range 335 345 (by decide)]
    refine function_eq (by decide +kernel) ?_
    rintro ⟨s, t, _⟩
    cases s <;> cases t <;> kernel_rfl
  · rintro ⟨s, t, _⟩
    cases s <;> cases t <;> try rfl
    all_goals
      simp only [joinBody, hull, joinSpan, Unsigned.select]
      rfl

end Blood.Prove.Numeric.Kernel.Tagged
