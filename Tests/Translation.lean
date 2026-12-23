import Tests.LLVMProof
import Tests.LLVMArithmetic
import Blood.Scalar.Scan
import Tests.Fixtures
import Tests.GraphResults
import Tests.SourceText

/-! Translation validation of complete functions, with independent
observations at the three stages. -/
namespace Blood.Scalar.Sample
open Blood.Compiler (verify)
open Blood.LLVM (Answer)

set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

/-- The twenty pairs of compiler artifacts in the order of the source file. -/
def translations : List Translation :=
  [⟨sliceRead, Compiler.Fixtures.sliceRead, LLVM.Sample.sliceRead, rfl⟩,
   ⟨wrapped, Compiler.Fixtures.wrapped, LLVM.Sample.wrapped, rfl⟩,
   ⟨checkedAdd, Compiler.Fixtures.checkedAdd, LLVM.Sample.checkedAdd, rfl⟩,
   ⟨quotient, Compiler.Fixtures.quotient, LLVM.Sample.quotient, rfl⟩,
   ⟨maximum, Compiler.Fixtures.maximum, LLVM.Sample.maximum, rfl⟩,
   ⟨shifted, Compiler.Fixtures.shifted, LLVM.Sample.shifted, rfl⟩,
   ⟨wordSub, Compiler.Fixtures.wordSub, LLVM.Sample.wordSub, rfl⟩,
   ⟨wordMul, Compiler.Fixtures.wordMul, LLVM.Sample.wordMul, rfl⟩,
   ⟨wordMod, Compiler.Fixtures.wordMod, LLVM.Sample.wordMod, rfl⟩,
   ⟨rightShift, Compiler.Fixtures.rightShift, LLVM.Sample.rightShift, rfl⟩,
   ⟨wordOr, Compiler.Fixtures.wordOr, LLVM.Sample.wordOr, rfl⟩,
   ⟨wordAnd, Compiler.Fixtures.wordAnd, LLVM.Sample.wordAnd, rfl⟩,
   ⟨wrapSub, Compiler.Fixtures.wrapSub, LLVM.Sample.wrapSub, rfl⟩,
   ⟨wrapMul, Compiler.Fixtures.wrapMul, LLVM.Sample.wrapMul, rfl⟩,
   ⟨wrapShift, Compiler.Fixtures.wrapShift, LLVM.Sample.wrapShift, rfl⟩,
   ⟨wrapDiv, Compiler.Fixtures.wrapDiv, LLVM.Sample.wrapDiv, rfl⟩,
   ⟨trapOrder, Compiler.Fixtures.trapOrder, LLVM.Sample.trapOrder, rfl⟩,
   ⟨safeDiv, Compiler.Fixtures.safeDiv, LLVM.Sample.safeDiv, rfl⟩,
   ⟨nestedOps, Compiler.Fixtures.nestedOps, LLVM.Sample.nestedOps, rfl⟩,
   ⟨nestedSlice, Compiler.Fixtures.nestedSlice, LLVM.Sample.nestedSlice, rfl⟩]

private theorem agree {t : Translation} (a : Inputs t.src.abi) (outside extra : Nat)
    {v : Answer} {n : Nat}
    (mid : Recover.check t.src t.ir 4 = true)
    (dest : t.dst.eval n (t.args a) = some v)
    (enough : n ≤ 6) (src : answer (t.src.call a) = v) :
    graph t.ir (memory t.src.abi a outside) = some (answer (t.src.call a)) ∧
    t.dst.eval (6 + extra) (t.args a) = some (answer (t.src.call a)) := by
  have done := LLVM.Function.eval_more dest (6 + extra - n)
  rw [Nat.add_sub_of_le (by omega : n ≤ 6 + extra)] at done
  exact ⟨Recover.correct mid a outside, src.symm ▸ done⟩

theorem source_coverage : translations.map Translation.src = definitions := rfl

theorem target_coverage : (translations.map Translation.dst).Perm LLVM.Sample.emitted := by
  decide +kernel

theorem validated (t : Translation) (mem : t ∈ translations) : t.Valid := by
  simp only [translations, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨rfl, ⟨(verify _ 32).get (by decide)⟩, by decide, ?_⟩
    intro a outside extra
  · change Slice × U64 at a
    obtain ⟨xs, i⟩ := a
    refine agree _ outside extra (by decide)
      (LLVM.Sample.slice_result xs i) (by decide) ?_
    change answer (xs.get i) = _
    unfold Slice.get
    split <;> rfl
  · change U64 at a
    exact agree _ outside extra (by decide)
      (LLVM.Sample.wrapped_result a) (by decide) rfl
  · change U64 at a
    refine agree _ outside extra (by decide)
      (LLVM.Sample.checked_result a) (by decide) ?_
    change answer (if h : a.val + 1 < 2^64 then .ok ⟨a.val + 1, h⟩ else .error .overflow) = _
    split <;> rfl
  · change U64 × U64 at a
    obtain ⟨x, y⟩ := a
    refine agree _ outside extra (by decide)
      (LLVM.Sample.quotient_result x y) (by decide) ?_
    change answer (Operator.div.eval .checked x y) = _
    simp only [Operator.eval]
    split <;> rfl
  · change U64 × U64 at a
    obtain ⟨x, y⟩ := a
    refine agree _ outside extra (by decide)
      (LLVM.Sample.maximum_result x y) (by decide) ?_
    change answer (if x.val > y.val then .ok x else .ok y) = _
    split <;> rfl
  · change U64 × U64 at a
    obtain ⟨x, y⟩ := a
    refine agree _ outside extra (by decide)
      (LLVM.Sample.shifted_result x y) (by decide) ?_
    change answer (Except.bind
      (if y.val < 64 then .ok (low (x.val <<< y.val)) else .error .shift)
      (fun z => Operator.bitXor.eval .checked z x)) = _
    split <;> rfl

  · change U64 × U64 at a
    exact agree _ outside extra (by decide) (sub_correct a.1 a.2) (by decide) rfl
  · change U64 × U64 at a
    exact agree _ outside extra (by decide) (mul_correct a.1 a.2) (by decide) rfl
  · change U64 × U64 at a
    exact agree _ outside extra (by decide) (mod_correct a.1 a.2) (by decide) rfl
  · change U64 × U64 at a
    exact agree _ outside extra (by decide) (shr_correct a.1 a.2) (by decide) rfl
  · change U64 × U64 at a
    exact agree _ outside extra (by decide) (or_correct a.1 a.2) (by decide) rfl
  · change U64 × U64 at a
    exact agree _ outside extra (by decide) (and_correct a.1 a.2) (by decide) rfl
  · change U64 × U64 at a
    exact agree _ outside extra (by decide) (wrap_sub_correct a.1 a.2) (by decide) rfl
  · change U64 × U64 at a
    exact agree _ outside extra (by decide) (wrap_mul_correct a.1 a.2) (by decide) rfl
  · change U64 × U64 at a
    exact agree _ outside extra (by decide) (wrap_shift_correct a.1 a.2) (by decide) rfl
  · change U64 × U64 at a
    exact agree _ outside extra (by decide) (div_correct a.1 a.2) (by decide) rfl
  · change U64 × U64 at a
    exact agree _ outside extra (by decide) (order_correct a.1 a.2) (by decide) rfl
  · change U64 × U64 at a
    exact agree _ outside extra (by decide) (safeDiv_correct a.1 a.2) (by decide) rfl
  · change U64 × U64 at a
    exact agree _ outside extra (by decide) (nested_correct a.1 a.2) (by decide) rfl
  · change Slice × U64 at a
    exact agree _ outside extra (by decide) (nested_slice_correct a.1 a.2) (by decide) rfl

end Blood.Scalar.Sample
