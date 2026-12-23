import Tests.Kernel.Saturating

namespace Blood.Prove.Numeric.Kernel.Unsigned
open Blood.Surface.Tests Interval

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

/-- The inversion guard occurring before both arithmetic dispatches. -/
def reversed (a b : USpan) : Option Bool :=
  if decide (a.lo > a.hi) then some true else some (decide (b.lo > b.hi))

theorem reversed_eq (a b : USpan) : reversed a b =
    some (decide (a.math.lo > a.math.hi) || decide (b.math.lo > b.math.hi)) := by
  simp only [reversed, USpan.math, gt_iff_lt, UInt64.lt_iff_toNat_lt]
  cases decide (a.hi.toNat < a.lo.toNat) <;> rfl

private def arithmeticBody (op : Arith) (a b : USpan) (cap : UInt64)
    (p : Policy) : Option (Option USpan) :=
  (reversed a b).bind fun bad =>
    if bad then some none
    else match p with
      | .strict => strict a b cap op
      | .saturating => saturating a b cap op

/-- The model implementation at the source calling convention. -/
def arithmetic : Procedure :=
  ⟨⟨"uspan_arith", [("op", .arithmetic), ("a", .span), ("b", .span),
      ("max", .uint), ("policy", .policy)], .maybe .span⟩,
    fun f => some ((arith f.1 f.2.1.math f.2.2.1.math f.2.2.2.1.toNat
      f.2.2.2.2.1).map USpan.pack)⟩

private theorem parsed :
    read (comparison :: lattice) arithmetic.header (excerpt kernel 138 161) =
    some (fun f => arithmeticBody f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1) := by
  rw [read, read_range 138 161 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨op, a, b, cap, policy, _⟩
  cases op <;> cases policy <;> kernel_rfl

private theorem arithmetic_eval (op : Arith) (a b : USpan) (cap : UInt64) (p : Policy) :
    arithmeticBody op a b cap p =
      some ((arith op a.math b.math cap.toNat p).map USpan.pack) := by
  unfold arithmeticBody
  rw [reversed_eq, Option.bind_some]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split
  · rename_i bad
    rw [inverted bad]
    rfl
  · rename_i good
    have ha : a.math.lo ≤ a.math.hi := Nat.le_of_not_gt (fun h => good (.inl h))
    have hb : b.math.lo ≤ b.math.hi := Nat.le_of_not_gt (fun h => good (.inr h))
    cases p with
    | strict => exact strict_eval ha hb cap op
    | saturating => exact saturating_eval ha hb cap op

theorem arithmetic_link : link (comparison :: lattice) (excerpt kernel 138 161) =
    some (arithmetic :: comparison :: lattice) := by
  apply link_eq
  erw [parsed]
  exact congrArg some (funext fun _ => arithmetic_eval ..)

end Blood.Prove.Numeric.Kernel.Unsigned
