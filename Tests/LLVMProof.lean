import Tests.LLVMText
import Blood.LLVM.Eval

namespace Blood.LLVM.Sample
open Blood.Scalar

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem wrapped_result (x : U64) :
    wrapped.eval 2 x = some (.value ((x.val + 1) % 2^64)) := by rfl

theorem checked_result (x : U64) :
    checkedAdd.eval 3 x =
      some (if x.val + 1 < 2^64 then .value (x.val + 1) else .overflow) := by
  change run checkedAdd.blocks 1 (if decide (2^64 ≤ x.val + 1) then "ov_trap_0" else "ov_ok_0") _ = _
  by_cases h : x.val + 1 < 2^64
  · rw [ite_eq_left h, ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
    exact congrArg (fun n => some (Answer.value n)) (Nat.mod_eq_of_lt h)
  · rw [ite_eq_right h, ite_eq_left (by simp only [decide_eq_true_eq]; omega)]
    rfl

theorem maximum_result (x y : U64) :
    maximum.eval 5 (x, y) = some (.value (if x.val > y.val then x.val else y.val)) := by
  change run maximum.blocks 3 (if decide (x.val > y.val) then "bb_2" else "bb_3") _ = _
  by_cases h : x.val > y.val <;> simp only [decide_eq_true_eq, h, ↓reduceIte] <;> rfl

theorem quotient_result (x y : U64) :
    quotient.eval 3 (x, y) =
      some (if y.val = 0 then .division else .value (x.val / y.val)) := by
  change run quotient.blocks 1 (if decide (y.val = 0) then "dz_trap_0" else "dz_nz_0") _ = _
  by_cases h : y.val = 0
  · simp only [decide_eq_true_eq, h, ↓reduceIte]
    rfl
  · simp only [decide_eq_true_eq, h, ↓reduceIte]
    change Option.bind (Option.bind (Option.bind (if y.val = 0 then none else some (x.val / y.val)) _) _) _ = _
    rw [ite_eq_right h]
    rfl

theorem shifted_result (x y : U64) :
    shifted.eval 3 (x, y) =
      some (if y.val < 64 then .value (((x.val <<< y.val) % 2^64) ^^^ x.val) else .shift) := by
  change run shifted.blocks 1 (if decide (y.val ≥ 64) then "sh_trap_0" else "sh_ok_0") _ = _
  by_cases h : y.val < 64
  · rw [ite_eq_left h, ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
    change Option.bind (Option.bind (Option.bind
      (if y.val < 64 then some ((x.val <<< y.val) % 2^64) else none) _) _) _ = _
    rw [ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_left (by simp only [decide_eq_true_eq]; omega)]
    rfl

theorem slice_result (xs : Slice) (i : U64) :
    sliceRead.eval 3 (xs, i) =
      some (if h : i.val < xs.size then .value (xs.read ⟨i.val, h⟩).val else .bounds) := by
  have valid : xs.size ≤ 9223372036854775807 := by have := xs.extent; omega
  change Option.bind (Option.bind
    (if decide (xs.size ≤ 9223372036854775807) then some (_ : Frame) else none) _) _ = _
  rw [ite_eq_left (decide_eq_true valid)]
  change run sliceRead.blocks 1 (if decide (i.val ≥ xs.size) then "idx_trap_0" else "idx_ok_0") _ = _
  by_cases h : i.val < xs.size
  · rw [dite_eq_left h, ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
    change Option.bind (Option.bind
      (if 0 + i.val ≤ xs.size then some (_ : Frame) else none) _) _ = _
    rw [ite_eq_left (by omega)]
    change Option.bind (Option.bind (Option.bind
      (if ok : 0 + i.val < xs.size then some (xs.read ⟨0 + i.val, ok⟩).val else none) _) _) _ = _
    have ok : 0 + i.val < xs.size := by omega
    rw [dite_eq_left ok]
    exact congrArg (fun j => some (Answer.value (xs.read j).val))
      (Fin.ext (show (⟨0 + i.val, ok⟩ : Fin xs.size).val = (⟨i.val, h⟩ : Fin xs.size).val from
        Nat.zero_add i.val))
  · rw [dite_eq_right h, ite_eq_left (by simp only [decide_eq_true_eq]; omega)]
    rfl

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
