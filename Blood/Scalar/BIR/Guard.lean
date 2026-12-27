import Blood.Scalar.BIR.Facts

namespace Blood.Scalar.BIR
open Compiler Compiler.BIR

variable {k : ABI}

/-- Sufficient local rules for eliminating an arithmetic check. The
two branch outcomes give different orders for a subtraction. -/
def arithmeticGuard (path : History k) (a b : Expr k) : Operator → Bool
  | .add => restores a b
  | .sub => path.contains (.greater a b) || path.contains (.atMost b a)
  | .mul => match b with
    | .lit scale => path.any (scaleBound a scale)
    | _ => false
  | .div | .rem => path.contains (.greater b (.lit 0)) || path.any (usedDivisor b)
  | .shl | .shr => path.contains (.greater (.lit 64) b)
  | .bitAnd | .bitOr | .bitXor => true

/-- Already computed expressions include earlier successful reads of
the same immutable slice at the same index. -/
def proves (path : History k) (e : Expr k) : Bool :=
  availableValue path e || match e with
    | .binary op a b =>
      availableValue path a && availableValue path b && arithmeticGuard path a b op
    | .var .. | .lit .. | .ifGt .. | .read .. => false

variable {c : Recover.Call k} {path : History k} {a b e : Expr k} {x y : U64} {op : Operator}

/-- Every accepted bound implies an actual result, without assuming
that arbitrary intermediate arithmetic is total. -/
theorem Known.binary (known : Known c path) (ha : a.eval c.mode c.args = .ok x)
    (hb : b.eval c.mode c.args = .ok y)
    (test : arithmeticGuard path a b op = true) :
    ∃ z, op.eval c.mode x y = .ok z := by
  cases op <;> simp only [arithmeticGuard, List.contains_iff_mem, Bool.or_eq_true] at test
  case add =>
    cases hm : c.mode with
    | wrap => exact ⟨_, rfl⟩
    | checked =>
      have room := restores_lt ha hb hm test
      simp only [Operator.eval, Scalar.arithmetic, dite_eq_left room]
      exact ⟨_, rfl⟩
  case sub =>
    have le : y.val ≤ x.val := by
      rcases test with gt | le
      · exact Nat.le_of_lt (known.greater gt ha hb)
      · exact known.atMost le hb ha
    cases c.mode with
    | wrap => exact ⟨_, rfl⟩
    | checked =>
      simp only [Operator.eval, ite_eq_left le]
      exact ⟨_, rfl⟩
  case mul =>
    split at test <;> try contradiction
    cases hb
    have room := known.product ha test
    cases c.mode with
    | wrap => exact ⟨_, rfl⟩
    | checked =>
      simp only [Operator.eval, Scalar.arithmetic, dite_eq_left room]
      exact ⟨_, rfl⟩
  case div | rem =>
    have NZ : y.val ≠ 0 := test.elim (fun gt => Nat.ne_of_gt (known.greater gt hb rfl))
      (known.nonzero hb)
    simp [Operator.eval, NZ]
  case shl | shr =>
    have lt : y.val < 64 := known.greater test rfl hb
    cases c.mode <;> simp [Operator.eval, Scalar.shift, lt]
  case bitAnd | bitOr | bitXor => exact ⟨_, rfl⟩

theorem Known.defined (known : Known c path) (test : proves path e = true) : Defined c e := by
  unfold proves at test
  rw [Bool.or_eq_true] at test
  rcases test with seen | op
  · exact known.value seen
  · split at op <;> try contradiction
    simp only [Bool.and_eq_true] at op
    obtain ⟨x, ha⟩ := known.value op.1.1
    obtain ⟨y, hb⟩ := known.value op.1.2
    obtain ⟨z, hz⟩ := known.binary ha hb op.2
    exact ⟨z, by simp only [Expr.eval, ha, hb, ok_bind, hz]⟩

end Blood.Scalar.BIR
