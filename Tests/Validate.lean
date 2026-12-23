import Tests.Translation

namespace Blood.Scalar.Sample
open LLVM (Label Term)

private def replaceExit (block : Label) (term : Term) : Translation :=
  let f := LLVM.Sample.quotient
  let changed := f.blocks.map fun b => if b.label = block then {b with term := term} else b
  ⟨quotient, Compiler.Fixtures.quotient, {f with blocks := changed}, rfl⟩

-- An undefined result, the wrong trap and the wrong operand all fail.
private def missingGuard := replaceExit "bb_0" (.jump "dz_nz_0")
private def wrongTrap := replaceExit "dz_trap_0" (.trap .overflow 0)
private def wrongResult := replaceExit "dz_nz_0" (.ret (.reg "r_0"))

example : missingGuard.matches 6 = false ∧ missingGuard.dst.eval 6 (7, 0) = none := by decide
example : wrongTrap.matches 6 = false ∧ wrongTrap.dst.eval 6 (7, 0) = some .overflow := by decide
example : wrongResult.matches 6 = false ∧ wrongResult.dst.eval 6 (7, 2) = some (.value 7) :=
  by decide
example : [missingGuard, wrongTrap, wrongResult].any (Translation.check standard) = false :=
  by decide

-- Even a valid target cannot justify silently substituting a different graph.
private def wrongGraph : Translation :=
  ⟨quotient, Compiler.Fixtures.wordMod, LLVM.Sample.quotient, rfl⟩
example : wrongGraph.matches 6 = true ∧ wrongGraph.check standard = false := by decide

-- Adding a no-wrap assertion to a wrapping computation makes the maximum
-- input undefined, even though small inputs agree with the original.
private def wrongFlag : Translation :=
  let f := LLVM.Sample.wrapped
  let changed := f.blocks.map fun b => if b.label = ("bb_0" : Label) then
    {b with code := [.load "r_1" "slot_0",
      .binary "r_2" (.arith .add .nuw) (.reg "r_1") (.lit 1)]} else b
  ⟨wrapped, Compiler.Fixtures.wrapped, {f with blocks := changed}, rfl⟩
example : wrongFlag.dst.eval 2 (4 : U64) = some (.value 5) := by decide
example : wrongFlag.dst.eval 2 (0xffffffffffffffff : U64) = none := by decide
example : wrongFlag.check standard = false := by decide

private def actual : Translation :=
  ⟨quotient, Compiler.Fixtures.quotient, LLVM.Sample.quotient, rfl⟩

example : actual.check {standard with llvm := 2} = false := by decide
example : actual.check {standard with graph := 0} = false := by decide
example : actual.ValidAt ⟨48, 9, 10⟩ := Translation.correct (by decide)

end Blood.Scalar.Sample
