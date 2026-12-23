import Tests.Residual

namespace Blood.LLVM.Sample
open Blood.Scalar Residual

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem wrapped_result (x : U64) :
    wrapped.eval 2 x = some (.value ((x.val + 1) % 2^64)) := by
  refine (reduce wrapped 2 x (by decide)).trans ?_
  change Plan.eval ⟨x.val, 0, none⟩ _ = _
  conv => lhs; arg 2; cbv
  rfl

theorem checked_result (x : U64) :
    checkedAdd.eval 3 x =
      some (if x.val + 1 < 2^64 then .value (x.val + 1) else .overflow) := by
  refine (reduce checkedAdd 3 x (by decide)).trans ?_
  change Plan.eval ⟨x.val, 0, none⟩ _ = _
  conv => lhs; arg 2; cbv
  simp only [Plan.eval, Test.eval, Num.eval]
  simp only [Arith.overflow, Arith.low, decide_eq_true_eq]
  by_cases h : x.val + 1 < 2^64
  · rw [ite_eq_right (by omega), ite_eq_left h, Nat.mod_eq_of_lt h]
  · rw [ite_eq_left (by omega), ite_eq_right h]

theorem maximum_result (x y : U64) :
    maximum.eval 5 (x, y) = some (.value (if x.val > y.val then x.val else y.val)) := by
  refine (reduce maximum 5 (x, y) (by decide)).trans ?_
  change Plan.eval ⟨x.val, y.val, none⟩ _ = _
  conv => lhs; arg 2; cbv
  simp only [Plan.eval, Test.eval, Num.eval]
  simp only [Pred.eval, decide_eq_true_eq]
  split <;> rfl

theorem quotient_result (x y : U64) :
    quotient.eval 3 (x, y) =
      some (if y.val = 0 then .division else .value (x.val / y.val)) := by
  refine (reduce quotient 3 (x, y) (by decide)).trans ?_
  change Plan.eval ⟨x.val, y.val, none⟩ _ = _
  conv => lhs; arg 2; cbv
  simp only [Plan.eval, Test.eval, Num.eval]
  simp only [Pred.eval, Bin.value, Bin.valid, decide_eq_true_eq]
  by_cases h : y.val = 0 <;> simp [h]

theorem shifted_result (x y : U64) :
    shifted.eval 3 (x, y) =
      some (if y.val < 64 then .value (((x.val <<< y.val) % 2^64) ^^^ x.val) else .shift) := by
  refine (reduce shifted 3 (x, y) (by decide)).trans ?_
  change Plan.eval ⟨x.val, y.val, none⟩ _ = _
  conv => lhs; arg 2; cbv
  simp only [Plan.eval, Test.eval, Num.eval]
  simp only [Pred.eval, Bin.value, Bin.valid, decide_eq_true_eq, ↓reduceIte]
  split <;> split <;> first | rfl | omega

theorem slice_result (xs : Slice) (i : U64) :
    sliceRead.eval 3 (xs, i) =
      some (if h : i.val < xs.size then .value (xs.read ⟨i.val, h⟩).val else .bounds) := by
  refine (reduce sliceRead 3 (xs, i) (by decide)).trans ?_
  change Plan.eval ⟨0, i.val, some xs⟩ _ = _
  conv => lhs; arg 2; cbv
  have valid : xs.size ≤ 9223372036854775807 := by have := xs.extent; omega
  simp only [Plan.eval, Test.eval, Num.eval, Option.map_some, Option.getD_some, Nat.zero_add]
  simp only [Pred.eval, Args.read, Option.any_some, Option.bind_eq_bind, Option.bind_some,
    decide_eq_true_eq, valid, ↓reduceIte]
  by_cases h : i.val < xs.size
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [dite_eq_left h]
    rfl
  · rw [ite_eq_left (by omega), dite_eq_right h]

-- The result depends on the actual guard. Jumping over the division
-- check cannot be mistaken for an execution of the runtime trap.
private def unguarded : Function :=
  { quotient with blocks := quotient.blocks.map fun b =>
    if b.label = ("bb_0" : Label) then { b with term := .jump "dz_nz_0" } else b }

example : unguarded.eval 3 (1, 0) = none := by decide
example : quotient.eval 3 (1, 0) = some .division := by decide
example : unguarded.render ≠ quotient.render := by decide +kernel
example : Bin.shl.eval 1 64 = none := by decide
example : (initial .unary (5 : U64)).load "slot_0" = none := by decide
example : exec (initial .unary (5 : U64)) (.assume "arg_0") = none := by rfl

end Blood.LLVM.Sample
