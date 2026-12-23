import Blood.Prove.Interval.Guards

namespace Blood.Prove.Interval.Tests
open Compiler

example : meet ⟨3, 8⟩ ⟨5, 17⟩ = some ⟨5, 8⟩ := by decide
example : meet ⟨6, 4⟩ ⟨0, 9⟩ = none := by decide
example : join ⟨3, 8⟩ ⟨12, 17⟩ = ⟨3, 17⟩ := by decide

-- The right operand need not fit the type of the left.
example : compareBound .lt ⟨3, 800⟩ 255 = some ⟨0, 255⟩ := by decide
example : compareBound .gt ⟨255, 800⟩ 255 = none := by decide
example : compareBound .ge ⟨255, 800⟩ 255 = some ⟨255, 255⟩ := by decide
example : compareBound .lt ⟨0, 0⟩ ceiling = none := by decide
example : compareBound .ne ⟨3, 3⟩ 8 = none ∧ 7 ≠ 3 := by decide

example : satAdd ceiling 1 = ceiling := by decide
example : satAdd ceiling ceiling = ceiling := by decide
example : satSub 9 10 = 0 := by decide
example : satMul 0 ceiling ceiling = 0 := by decide
example : satMul ceiling 2 ceiling = ceiling := by decide

example : arith .add ⟨1, 7⟩ ⟨3, 248⟩ 255 .strict = some ⟨4, 255⟩ := by decide
example : arith .add ⟨1, 7⟩ ⟨3, 249⟩ 255 .strict = none := by decide
example : arith .add ⟨1, 7⟩ ⟨3, 249⟩ 255 .saturating = some ⟨4, 255⟩ := by decide
example : arith .sub ⟨2, 8⟩ ⟨1, 3⟩ 255 .strict = none := by decide
example : arith .sub ⟨2, 8⟩ ⟨1, 3⟩ 255 .saturating = some ⟨0, 7⟩ := by decide
example : arith .mul ⟨1, 17⟩ ⟨1, 15⟩ 255 .strict = some ⟨1, 255⟩ := by decide
example : arith .mul ⟨1, 17⟩ ⟨1, 16⟩ 255 .strict = none := by decide
example : arith .mul ⟨1, 17⟩ ⟨1, 16⟩ 255 .saturating = some ⟨1, 255⟩ := by decide
example : arith .mul ⟨1, 0⟩ ⟨1, 2⟩ 255 .saturating = none := by decide

-- A surviving-path interval by itself cannot justify guard removal.
example : arith .add ⟨ceiling, ceiling⟩ ⟨1, 1⟩ ceiling .saturating = some ⟨ceiling, ceiling⟩ ∧
    Binary.add.eval .checked ceiling 1 = .error .overflow ∧
    (LLVM.Bin.arith .add .nuw).eval ceiling 1 = none := ⟨rfl, rfl, rfl⟩

example : divRem .div ⟨16, 32⟩ ⟨0, 4⟩ .strict = none := by decide
example : divRem .div ⟨16, 32⟩ ⟨0, 4⟩ .saturating = some ⟨4, 32⟩ := by decide
example : divRem .rem ⟨16, 32⟩ ⟨0, 0⟩ .saturating = none := by decide
example : divRem .rem ⟨16, 32⟩ ⟨39, 50⟩ .strict = some ⟨16, 32⟩ := by decide
example : divRem .rem ⟨16, 32⟩ ⟨0, 4⟩ .strict = some ⟨0, 3⟩ ∧
    Binary.rem.eval .checked 16 0 = .error .zeroDivisor ∧
    LLVM.Bin.urem.eval 16 0 = none := ⟨rfl, rfl, rfl⟩

-- This use of the optimization rule quantifies over all operand pairs.
example (x y : Nat) (left : 1 ≤ x ∧ x ≤ 17) (right : 1 ≤ y ∧ y ≤ 15) :
    ∃ n, Binary.mul.eval .checked x y = .ok n ∧
      (LLVM.Bin.arith .mul .nuw).eval x y = some n ∧ (Span.mk 1 255).Holds n := by
  apply eliminate_overflow (op := .mul) (a := ⟨1, 17⟩) (b := ⟨1, 15⟩) _ _ _ left right
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · decide

end Blood.Prove.Interval.Tests
