import Blood.Compiler.Types.Program.Child

namespace Blood.Compiler.Types.Program

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The field notations for function and closure differ, but both
signatures put the result at position `params.length`. -/
theorem child_exact (lib : Imports) (n : Ty) (i : Nat) :
    child.body.run (meaning lib) (n, i, ()) = some n.children[i]? := by
  rw [← Ty.childAt_eq]
  cases n <;> try rfl
  all_goals
    simp [child, sigChild, Prove.Source.Typed.Block.run,
      Prove.Source.Typed.Term.eval, Prove.Source.Typed.Choices.eval,
      Prove.Source.Typed.prepend, read, ref, Prove.Source.resolve, Prove.Source.Ref.get,
      meaning, unary, binary, select, Node.select, Element.get, oneChild, alternatives,
      literal, Ty.childAt, Ty.signatureAt]
    split <;> simp_all
  all_goals split <;> rfl

/-- Storage is deliberately a stricter notion than child traversal. -/
theorem stored_exact {lib : Imports} (ok : ∀ t, lib.children t = some t.children) (n : Ty) :
    stored.body.run (meaning lib) (n, ()) = some n.stored := by
  cases n <;> first | rfl | exact ok _

end Blood.Compiler.Types.Program
