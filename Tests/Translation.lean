import Blood.Scalar.Validate
import Tests.Residual
import Tests.Fixtures
import Tests.GraphResults
import Tests.SourceText

/-! Translation validation of complete functions, with independent
observations at the three stages. -/
namespace Blood.Scalar.Sample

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

theorem source_coverage : translations.map Translation.src = definitions := rfl

theorem target_coverage : (translations.map Translation.dst).Perm LLVM.Sample.emitted := by
  decide +kernel

/-- The kernel executes the same check on all translations. -/
theorem accepted : translations.all (Translation.check standard) = true := by
  decide +kernel

theorem validated (t : Translation) (mem : t ∈ translations) : t.Valid :=
  Translation.correct (List.all_eq_true.mp accepted t mem)

end Blood.Scalar.Sample
