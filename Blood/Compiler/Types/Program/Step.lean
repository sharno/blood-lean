import Blood.Compiler.Types.Program.Arms

namespace Blood.Compiler.Types.Program
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {lib : Imports}

/-- An exact account of every `ty_step` call, including bad indices and
inference variables. The two type tables need not be related. -/
theorem step_exact (ok : Ready lib) (a b : List Ty) (x y : Nat) (r : Rule) :
    compare.body.run (meaning lib) (a, x, b, y, r, ()) = some (step a x b y r) := by
  change ((if decide (x ≥ a.length) then some (decide (x ≥ a.length)) else
      some (decide (y ≥ b.length))).bind fun fail =>
    if fail then some Answer.differ else
      ((a[x]?).bind fun p => b[y]?.bind fun q => some (p, q)).bind fun pq =>
        arms.eval (meaning lib) pq
          ((if Rule.collapse = r then some () else none).isSome, y, x, a, x, b, y, r, ())) = _
  by_cases left : x < a.length
  · by_cases right : y < b.length
    · have collapse : (if Rule.collapse = r then some () else none).isSome =
          decide (Rule.collapse = r) := by cases r <;> rfl
      simp only [Nat.not_le.mpr left, Nat.not_le.mpr right,
        decide_false, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
        List.getElem?_eq_getElem left, List.getElem?_eq_getElem right, step, collapse]
      exact dispatch_exact ok _ _
    · simp [left, Nat.not_le.mpr left, Nat.le_of_not_gt right, step]
  · simp [Nat.le_of_not_gt left, step]

end Blood.Compiler.Types.Program
