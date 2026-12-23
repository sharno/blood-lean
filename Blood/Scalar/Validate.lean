import Blood.Scalar.Emit.Lower
import Blood.Scalar.Scan
import Blood.LLVM.Correct
import Blood.LLVM.Simplify

namespace Blood.Scalar
open Blood.LLVM.Residual

/-- Compare a target function with the reference lowering modulo
tests already established by the current path. -/
def Translation.matches (t : Translation) (fuel : Nat) : Bool :=
  (compile t.dst fuel).any fun p => decide (simplify [] p = simplify [] (Emit.emit t.src))

/-- One executable check for the complete triple. The dependent type
of Translation already requires equal source and target ABIs. -/
def Translation.check (budget : Budget) (t : Translation) : Bool :=
  t.src.name == t.dst.name &&
  (Compiler.verify t.ir budget.ownership).isSome &&
  t.ir.scalarBody &&
  Recover.check t.src t.ir budget.graph &&
  t.matches budget.llvm

private theorem same_inputs (t : Translation) (a : Inputs t.src.abi) :
    inputs t.dst.abi (t.args a) = inputs t.src.abi a := by
  have transport {k l : ABI} (eq : k = l) (args : Inputs k) :
      inputs l (eq ▸ args) = inputs k args := by cases eq; rfl
  exact transport t.signature a

/-- Every accepted LLVM artifact has the same observable result as the
source on every input. A missing answer cannot pass as a trap. -/
theorem Translation.target_correct {t : Translation} {fuel : Nat}
    (checked : t.matches fuel = true) (a : Inputs t.src.abi) (extra : Nat) :
    t.dst.eval (fuel + extra) (t.args a) = some (answer (t.src.call a)) := by
  simp only [Translation.matches, Option.any_eq_true, decide_eq_true_eq] at checked
  obtain ⟨_, found, eq⟩ := checked
  apply certifies found
  rw [same_inputs, equivalent eq]
  exact Emit.correct t.src a

/-- Arbitrary accepted source, graph and LLVM triples agree on all
inputs and every larger pair of execution budgets. No per-function
semantic premise or optimizer-specific proof is needed from the caller. -/
theorem Translation.correct {t : Translation} {budget : Budget}
    (accepted : t.check budget = true) : t.ValidAt budget := by
  simp only [Translation.check, Bool.and_eq_true, beq_iff_eq] at accepted
  obtain ⟨⟨⟨⟨name, certificate⟩, scalar⟩, graphOK⟩, llvmOK⟩ := accepted
  refine ⟨name, ⟨(Compiler.verify t.ir budget.ownership).get certificate⟩, scalar, ?_⟩
  intro a outside graphExtra llvmExtra
  exact ⟨graph_more (Recover.correct graphOK a outside) graphExtra,
    target_correct llvmOK a llvmExtra⟩

end Blood.Scalar
