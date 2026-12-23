import Tests.Residual
import Tests.MoreGraphs

namespace Blood.Scalar.Sample
open Blood.LLVM.Residual

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- The only reduction here is on the closed LLVM syntax. All dynamic
-- guards remain as obligations for the arithmetic proofs below.
local macro "specialize_pair " fn:ident " with " a:ident b:ident : tactic =>
  `(tactic| (
    refine (LLVM.Sample.reduce $fn 6 ($a, $b) (by decide)).trans ?_
    change Plan.eval ⟨Fin.val $a, Fin.val $b, none⟩ _ = _
    conv => lhs; arg 2; cbv
    simp only [Plan.eval, Test.eval, Num.eval]))

theorem sub_low (a b : U64) (le : b.val ≤ a.val) :
    (a.val + 2^64 - b.val) % 2^64 = a.val - b.val := by
  have small := a.isLt
  rw [show a.val + 2^64 - b.val = (a.val - b.val) + 2^64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem sub_correct (a b : U64) :
    LLVM.Sample.wordSub.eval 6 (a,b) = some (answer (wordSub.call (a,b))) := by
  specialize_pair LLVM.Sample.wordSub with a b
  change _ = some (answer (Operator.sub.eval .checked a b))
  simp only [LLVM.Arith.overflow, LLVM.Arith.low, decide_eq_true_eq, Operator.eval]
  by_cases h : b.val ≤ a.val
  · rw [ite_eq_right (by omega), ite_eq_left h, sub_low a b h]
    rfl
  · rw [ite_eq_left (by omega), ite_eq_right h]
    rfl

theorem mul_correct (a b : U64) :
    LLVM.Sample.wordMul.eval 6 (a,b) = some (answer (wordMul.call (a,b))) := by
  specialize_pair LLVM.Sample.wordMul with a b
  change _ = some (answer (arithmetic .checked (a.val * b.val)))
  simp only [LLVM.Arith.overflow, LLVM.Arith.low, decide_eq_true_eq, arithmetic]
  by_cases h : a.val * b.val < 2^64
  · rw [ite_eq_right (by omega), dite_eq_left h, Nat.mod_eq_of_lt h]
    rfl
  · rw [ite_eq_left (by omega), dite_eq_right h]
    rfl

theorem mod_correct (a b : U64) :
    LLVM.Sample.wordMod.eval 6 (a,b) = some (answer (wordMod.call (a,b))) := by
  specialize_pair LLVM.Sample.wordMod with a b
  change _ = some (answer (Operator.rem.eval .checked a b))
  simp only [LLVM.Pred.eval, LLVM.Bin.valid, LLVM.Bin.value, decide_eq_true_eq, Operator.eval]
  by_cases h : b.val = 0 <;> simp [h, answer]

theorem div_correct (a b : U64) :
    LLVM.Sample.wrapDiv.eval 6 (a,b) = some (answer (wrapDiv.call (a,b))) := by
  specialize_pair LLVM.Sample.wrapDiv with a b
  change _ = some (answer (Operator.div.eval .wrap a b >>= fun q => .ok (low (q.val + 1))))
  simp only [LLVM.Pred.eval, LLVM.Bin.valid, LLVM.Bin.value, decide_eq_true_eq, Operator.eval]
  by_cases h : b.val = 0 <;> simp [h] <;> rfl

theorem shr_correct (a b : U64) :
    LLVM.Sample.rightShift.eval 6 (a,b) = some (answer (rightShift.call (a,b))) := by
  specialize_pair LLVM.Sample.rightShift with a b
  change _ = some (answer (Operator.shr.eval .checked a b))
  simp only [LLVM.Pred.eval, LLVM.Bin.valid, LLVM.Bin.value, decide_eq_true_eq, Operator.eval,
    Scalar.shift]
  by_cases h : b.val < 64
  · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left h]
    exact congrArg (fun n => some (LLVM.Answer.value n))
      (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le a.val b.val) a.isLt)).symm
  · rw [ite_eq_left (by omega), ite_eq_right h]
    rfl

theorem and_correct (a b : U64) :
    LLVM.Sample.wordAnd.eval 6 (a,b) = some (answer (wordAnd.call (a,b))) := by
  specialize_pair LLVM.Sample.wordAnd with a b
  exact congrArg (fun n => some (LLVM.Answer.value n))
    (Nat.mod_eq_of_lt (Nat.and_lt_two_pow a.val b.isLt)).symm

theorem or_correct (a b : U64) :
    LLVM.Sample.wordOr.eval 6 (a,b) = some (answer (wordOr.call (a,b))) := by
  specialize_pair LLVM.Sample.wordOr with a b
  exact congrArg (fun n => some (LLVM.Answer.value n))
    (Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.isLt b.isLt)).symm

theorem wrap_sub_correct (a b : U64) :
    LLVM.Sample.wrapSub.eval 6 (a,b) = some (answer (wrapSub.call (a,b))) := by
  specialize_pair LLVM.Sample.wrapSub with a b
  change some (LLVM.Answer.value ((a.val + 2^64 - b.val) % 2^64)) = some (.value (a-b).val)
  have := b.isLt
  rw [Fin.val_sub, show a.val + 2^64 - b.val = 2^64 - b.val + a.val by omega]

theorem wrap_mul_correct (a b : U64) :
    LLVM.Sample.wrapMul.eval 6 (a,b) = some (answer (wrapMul.call (a,b))) := by
  specialize_pair LLVM.Sample.wrapMul with a b
  rfl

private theorem mask (n : Nat) : n &&& 63 = n % 64 := Nat.and_two_pow_sub_one_eq_mod n 6

theorem wrap_shift_correct (a b : U64) :
    LLVM.Sample.wrapShift.eval 6 (a,b) = some (answer (wrapShift.call (a,b))) := by
  specialize_pair LLVM.Sample.wrapShift with a b
  have count := Nat.mod_lt b.val (show 0 < 64 by decide)
  have small := Nat.lt_of_le_of_lt (Nat.shiftRight_le a.val (b.val % 64)) a.isLt
  simp only [LLVM.Bin.value, mask]
  simp only [LLVM.Bin.valid, decide_eq_true_eq, count, ↓reduceIte]
  change _ = some (LLVM.Answer.value
    (((a.val <<< (b.val % 64)) % 2^64) ^^^ ((a.val >>> (b.val % 64)) % 2^64)))
  rw [Nat.mod_eq_of_lt small]

-- The optimizer uses the true branch to omit the division guard.
theorem safeDiv_correct (a b : U64) :
    LLVM.Sample.safeDiv.eval 6 (a,b) = some (answer (safeDiv.call (a,b))) := by
  specialize_pair LLVM.Sample.safeDiv with a b
  change _ = some (answer (if b.val > 0 then Operator.div.eval .checked a b else .ok a))
  simp only [LLVM.Pred.eval, LLVM.Bin.value, LLVM.Bin.valid, decide_eq_true_eq, Operator.eval]
  by_cases h : b.val > 0
  · simp [h, Nat.ne_of_gt h, answer]
  · simp [h, answer]

-- Addition is marked nuw. The earlier checks imply that the sum is
-- bounded above by the original divisor, even without a separate guard.
theorem quotient_difference_bound (a b : U64) (ordered : a.val ≤ b.val) :
    a.val / b.val + (b.val - a.val) < 2^64 := by
  have := b.isLt
  have := Nat.div_le_self a.val b.val
  omega

private theorem order_source (a b : U64) :
    answer (trapOrder.call (a,b)) =
      (if b.val = 0 then .division else if a.val ≤ b.val then
        .value (a.val / b.val + (b.val - a.val)) else .overflow) := by
  change answer (do
    let q ← Operator.div.eval .checked a b
    let d ← Operator.sub.eval .checked b a
    Operator.add.eval .checked q d) = _
  simp only [Operator.eval]
  by_cases zero : b.val = 0
  · simp only [zero, ↓reduceIte]
    rfl
  · simp only [zero, ↓reduceIte, ok_bind]
    by_cases h : a.val ≤ b.val
    · simp only [h, ↓reduceIte, ok_bind, arithmetic, quotient_difference_bound a b h]
      rfl
    · simp only [h, ↓reduceIte]
      rfl

theorem order_correct (a b : U64) :
    LLVM.Sample.trapOrder.eval 6 (a,b) = some (answer (trapOrder.call (a,b))) := by
  specialize_pair LLVM.Sample.trapOrder with a b
  rw [order_source]
  simp only [LLVM.Bin.value, LLVM.Arith.low]
  simp only [LLVM.Pred.eval, LLVM.Bin.valid, LLVM.Arith.overflow, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  by_cases zero : b.val = 0
  · simp only [zero, ↓reduceIte]
  · rw [ite_eq_right zero, ite_eq_right zero, ite_eq_left zero]
    by_cases h : a.val ≤ b.val
    · have bound := quotient_difference_bound a b h
      rw [ite_eq_right (by omega), ite_eq_left h, sub_low b a h, ite_eq_left (by omega),
        Nat.mod_eq_of_lt bound]
    · rw [ite_eq_left (by omega), ite_eq_right h]

private theorem checked_double (n : Nat) :
    (if 2^64 ≤ n * 2 then some LLVM.Answer.overflow else some (.value ((n * 2) % 2^64))) =
      some (answer (arithmetic .checked (n * 2))) := by
  unfold arithmetic
  by_cases h : n * 2 < 2^64
  · rw [ite_eq_right (by omega), dite_eq_left h, Nat.mod_eq_of_lt h]
    rfl
  · rw [ite_eq_left (by omega), dite_eq_right h]
    rfl

theorem nested_correct (a b : U64) :
    LLVM.Sample.nestedOps.eval 6 (a,b) = some (answer (nestedOps.call (a,b))) := by
  specialize_pair LLVM.Sample.nestedOps with a b
  change _ = some (answer ((if a.val > b.val then Operator.sub.eval .checked a b
    else Operator.sub.eval .checked b a) >>= fun d => arithmetic .checked (d.val * 2)))
  simp only [LLVM.Bin.value, LLVM.Arith.low]
  simp only [LLVM.Pred.eval, LLVM.Bin.valid, LLVM.Arith.overflow, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Operator.eval]
  by_cases h : a.val > b.val
  · have le : b.val ≤ a.val := by omega
    simp only [h, ↓reduceIte, le, Nat.not_lt.mpr le, sub_low a b le, not_false_eq_true, ok_bind]
    exact checked_double _
  · have le : a.val ≤ b.val := by omega
    simp only [h, ↓reduceIte, le, sub_low b a le, not_false_eq_true, ok_bind]
    exact checked_double _

theorem nested_slice_correct (xs : Slice) (i : U64) :
    LLVM.Sample.nestedSlice.eval 6 (xs,i) = some (answer (nestedSlice.call (xs,i))) := by
  refine (LLVM.Sample.reduce LLVM.Sample.nestedSlice 6 (xs, i) (by decide)).trans ?_
  change Plan.eval ⟨0, i.val, some xs⟩ _ = some (answer (xs.get i >>= xs.get))
  conv => lhs; arg 2; cbv
  have valid : xs.size ≤ 9223372036854775807 := by have := xs.extent; omega
  simp only [Plan.eval, Test.eval, Num.eval, Option.map_some, Option.getD_some, Nat.zero_add]
  simp only [LLVM.Pred.eval, Option.any_some, decide_eq_true_eq, valid, ↓reduceIte]
  by_cases h : i.val < xs.size
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [Args.read, Option.bind_eq_bind, Option.bind_some, Slice.get, dite_eq_left h,
      ok_bind, Option.pure_def, Option.getD_some, Option.isSome_some, ↓reduceIte]
    by_cases next : (xs.read ⟨i.val, h⟩).val < xs.size
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [dite_eq_left next]
      rfl
    · rw [ite_eq_left (by omega), dite_eq_right next]
      rfl
  · rw [ite_eq_left (by omega), Slice.get, dite_eq_right h]
    rfl

end Blood.Scalar.Sample
