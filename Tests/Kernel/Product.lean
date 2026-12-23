import Tests.Kernel.Signed

namespace Blood.Prove.Numeric.Kernel.Signed
open Blood.Surface.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

/-- The verified signed dependencies of multiplication and division. -/
def basic := [sub, add, wraps, sat]

/-- Multiplication with the same exact-result interface as addition. -/
def mul : Procedure :=
  ⟨⟨"mul_i64", [("a", .sint), ("b", .sint)], .maybe .sint⟩,
    fun f => some (checkedMul f.1 f.2.1)⟩

-- Keep the partial division in the parsed expression until its divisor
-- is known to differ from zero and negative one.
private def reverse (a b : Int64) : Option (Option Int64) :=
  let p := a * b
  ((signedQuotient (· / ·) p a).bind fun q => some (q != b)).bind fun differs =>
    if differs then some none else some (some p)

private def negate (a : Int64) : Option (Option Int64) :=
  if decide (a = Int64.minValue) then some none else some (some (0 - a))

private def multiply (a b : Int64) : Option (Option Int64) :=
  (if decide (a = 0) then some true else some (decide (b = 0))).bind fun zero =>
    if zero then some (some 0)
    else if decide (a = 1) then some (some b)
    else if decide (b = 1) then some (some a)
    else if decide (a = -1) then negate b
    else if decide (b = -1) then negate a
    else reverse a b

theorem mul_link : link basic (excerpt kernel 193 201) = some (mul :: basic) := by
  refine install (fun f => multiply f.1 f.2.1) (by rw [read, read_range 193 201 (by decide)]; rfl) ?_
  rintro ⟨a, b, _⟩
  simp only [multiply, or_else, mul, checkedMul]
  simp only [decide_eq_true_eq]
  split <;> try rfl
  rename_i nz
  split <;> try rfl
  split <;> try rfl
  split
  · simp only [negate, negateChecked, decide_eq_true_eq]
    split <;> rfl
  rename_i neg
  split
  · simp only [negate, negateChecked, decide_eq_true_eq]
    split <;> rfl
  have nonzero : a ≠ 0 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at nz
    exact fun zero => nz (.inl zero)
  simp only [reverse, signedQuotient, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, nonzero, neg, and_false, or_self, ↓reduceIte,
    Option.bind_some]
  split <;> rfl

end Blood.Prove.Numeric.Kernel.Signed
