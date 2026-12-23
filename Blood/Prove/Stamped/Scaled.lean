import Blood.Prove.Stamped.Clamps

namespace Blood.Prove.Stamped
open Numeric

/-- A scaled comparison interpreted over unbounded integers. -/
def inequality (left right c : Int) (x y : Int) : Prop := left * x - right * y ≤ c

/-- Here the first argument is the scaled variable even when it appears
on the right of the original comparison. -/
def backward (scale c x y : Int) : Prop := y - scale * x ≤ c

/-- A constraint on x implies both endpoint tests used in the forward
solver. Neither variable needs to be nonnegative for this implication. -/
theorem forward_bounds {l r : Range} {scale c x y : Int} (positive : 0 < scale)
    (hx : l.Holds x) (hy : r.Holds y) (le : inequality scale 1 c x y) :
    x ≤ (r.hi + c) / scale ∧ scale * l.lo - c ≤ y := by
  rw [inequality, Int.one_mul] at le
  have low := Int.mul_le_mul_of_nonneg_left hx.1 (Int.le_of_lt positive)
  have high := hy.2
  rw [Int.le_ediv_iff_mul_le positive, Int.mul_comm x]
  omega

theorem backward_bounds {l r : Range} {scale c x y : Int} (positive : 0 < scale)
    (hx : l.Holds x) (hy : r.Holds y) (le : backward scale c x y) :
    -((c - r.lo) / scale) ≤ x ∧ y ≤ scale * l.hi + c := by
  unfold backward at le
  have high := Int.mul_le_mul_of_nonneg_left hx.2 (Int.le_of_lt positive)
  have low := hy.1
  have upper : -x ≤ (c - r.lo) / scale := by
    rw [Int.le_ediv_iff_mul_le positive, Int.neg_mul, Int.mul_comm x]
    omega
  omega

/-- Turn a refinement in reversed operand order back into the order
expected by the caller. -/
def TightenResult.swap : TightenResult → TightenResult
  | .conflict => .conflict
  | .same => .same
  | .narrowed a b => .narrowed b a

theorem TightenResult.swap_swap (out : TightenResult) : out.swap.swap = out := by
  cases out <;> rfl

theorem Cut.swap (a b : Cut) : (a.both b).swap = b.both a := by
  cases a <;> cases b <;> try rfl
  rename_i l r
  cases l <;> cases r <;> rfl

variable {s t : Span} {value : Option TightenResult} {law : Int → Int → Prop}

theorem Solves.swap (ok : Solves s t law value) :
    Solves t s (fun y x => law x y) (value.map TightenResult.swap) := by
  obtain ⟨out, rfl, refines, preserves⟩ := ok
  refine ⟨out.swap, rfl, ?_, ?_⟩
  · cases out with
    | same | conflict => trivial
    | narrowed a b => exact ⟨refines.2.1, refines.1, Or.symm refines.2.2⟩
  · intro b a y x db da hy hx le
    have kept := preserves a b x y da db hx hy le
    cases out with
    | same | conflict => exact kept
    | narrowed => exact ⟨kept.2, kept.1⟩

theorem Solves.weaken (ok : Solves s t law value) {p : Int → Int → Prop}
    (implies : ∀ x y, p x y → law x y) : Solves s t p value := by
  obtain ⟨out, rfl, refines, keeps⟩ := ok
  exact ⟨out, rfl, refines, fun a b x y da db hx hy h =>
    keeps a b x y da db hx hy (implies x y h)⟩

/-- The right update executes first. A conflict there prevents the
subsequent left-side computation from evaluating any primitive. -/
def Cut.finishRight (r : Cut) (l : Option Cut) : Option TightenResult :=
  r.next fun b => l.bind fun a => a.next fun x => some (changes x b)

theorem Cut.finishRight_some (r l : Cut) :
    r.finishRight (some l) = some (l.both r) := by cases r <;> cases l <;> rfl

end Blood.Prove.Stamped
