import Blood.LLVM.Correct
import Tests.LLVMText

namespace Blood.LLVM.Sample
open Residual Scalar

set_option maxRecDepth 8192 in
theorem all_specialize : emitted.all (fun f => (compile f 5).isSome) = true := by decide +kernel

-- Compute solely on the closed target syntax. The argument-dependent
-- computation is the much smaller Plan.eval on the right.
theorem reduce (f : Function) (n : Nat) (a : Inputs f.abi) (ok : (compile f n).isSome = true) :
    f.eval n a = ((compile f n).get ok).eval (inputs f.abi a) :=
  correct (Option.some_get ok).symm a

example : compile maximum 4 = none := by decide
example : (specialize (entry .binary) (.alloca "arg_0")).isSome = false := by decide
example : (specialize (entry .binary) (.load "r" "arg_0")).isSome = false := by decide
example : (specialize (entry .binary) (.assume "arg_1")).isSome = false := by decide

-- No-wrap subtraction and ordinary modular subtraction have different
-- semantics even when both instruction sequences contain no branches.
private def difference (flag : Wrap) : Function :=
  ⟨"difference", "example", .binary, .plain,
    [⟨"entry", [.binary "r" (.arith .sub flag) (.reg "arg_0") (.reg "arg_1")],
      .ret (.reg "r")⟩]⟩

example : (difference .nuw).eval 1 (0, 1) = none := by decide
example : (difference .modular).eval 1 (0, 1) = some (.value (2^64 - 1)) := by decide
example : (compile (difference .nuw) 1).bind (Plan.eval ⟨0, 1, none⟩) = none := by decide

end Blood.LLVM.Sample
