import Tests.Kernel.Product

namespace Blood.Prove.Numeric.Kernel.Signed
open Blood.Surface.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

private def rounded (name : String) (model : Int64 → Int64 → Option Int64) : Procedure :=
  ⟨⟨name, [("n", .sint), ("d", .sint)], .maybe .sint⟩,
    fun f => some (model f.1 f.2.1)⟩

/-- Euclidean quotient with a positive denominator. -/
def floor := rounded "floor_div_pos" floorDivPos

/-- Least integer upper bound on a rational quotient. -/
def ceil := rounded "ceil_div_pos" ceilDivPos

-- Both source bodies evaluate the quotient before the remainder.
-- The comparison and the correction are the only differences.
private def directed (sign : Int64 → Bool) (correct : Int64 → Int64 → Option Int64)
    (n d : Int64) : Option (Option Int64) :=
  if decide (d ≤ 0) then some none else
    (signedQuotient (· / ·) n d).bind fun q =>
      (signedQuotient (· % ·) n d).bind fun r =>
        if sign r then some (correct q 1) else some (some q)

private theorem directed_eval (sign : Int64 → Bool) (correct : Int64 → Int64 → Option Int64)
    (n d : Int64) : directed sign correct n d =
    some (if d ≤ 0 then none else if sign (n % d) then correct (n / d) 1 else some (n / d)) := by
  simp only [directed, decide_eq_true_eq]
  split
  · rfl
  · rename_i good
    have nz : d ≠ 0 := fun eq => good (by rw [eq]; decide)
    have neg : d ≠ -1 := fun eq => good (by rw [eq]; decide)
    simp only [signedQuotient, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, nz, neg,
      and_false, or_self, ↓reduceIte, Option.bind_some]
    split <;> rfl

theorem floor_link : link (mul :: basic) (excerpt kernel 204 209) =
    some (floor :: mul :: basic) := by
  refine install (fun f => directed (fun r => decide (r < 0)) checkedSub f.1 f.2.1)
    (by rw [read, read_range 204 209 (by decide)]; rfl) ?_
  intro f
  simp only [directed_eval, floor, rounded, floorDivPos, decide_eq_true_eq]

theorem ceil_link : link (floor :: mul :: basic) (excerpt kernel 212 217) =
    some (ceil :: floor :: mul :: basic) := by
  refine install (fun f => directed (fun r => decide (r > 0)) checkedAdd f.1 f.2.1)
    (by rw [read, read_range 212 217 (by decide)]; rfl) ?_
  intro f
  simp only [directed_eval, ceil, rounded, ceilDivPos, decide_eq_true_eq]

end Blood.Prove.Numeric.Kernel.Signed
