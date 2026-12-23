import Blood.Compiler.Types.Program.Base

namespace Blood.Compiler.Types.Program
open Prove.Source (Ref)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {lib : Imports} {table : List Ty} {x i : Nat}

/-- The successful-parent case reads only the selected row. -/
theorem at_row (missing : lib.absent = some Ty.absent) {p : Ty}
    (present : table[x]? = some p) (i : Nat) :
    kid.body.run (meaning lib) (table, x, i, ()) = some (p.indexedAt i |>.getD Ty.absent) := by
  obtain ⟨valid, found⟩ := List.getElem?_eq_some_iff.mp present
  cases p <;>
    simp [kid, element, sigElem, row, beyond, nodes, Prove.Source.Typed.Block.run,
      Prove.Source.Typed.Term.eval, Prove.Source.Typed.Choices.eval, Prove.Source.Typed.Actuals.eval,
      Prove.Source.Typed.prepend, read, ref, Prove.Source.resolve, Ref.get, meaning, binary,
      unary, select, Node.select, invoke, missing, Ty.indexedAt, Ty.signatureAt,
      found, valid, Nat.not_le.mpr valid]
  all_goals split <;> simp_all
  all_goals split <;> rfl

theorem kid_exact (missing : lib.absent = some Ty.absent) (table : List Ty) (x i : Nat) :
    kid.body.run (meaning lib) (table, x, i, ()) = some (Ty.kid table x i) := by
  cases h : table[x]? with
  | some p =>
    rw [at_row missing h]
    simp [Ty.kid, h]
  | none =>
    have bound := List.getElem?_eq_none_iff.mp h
    simp [kid, beyond, nodes, Prove.Source.Typed.Block.run,
      Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, read, ref,
      Prove.Source.resolve, Ref.get, meaning, binary, unary, invoke, missing, bound, Ty.kid, Prove.Source.Typed.Context.leave]

end Blood.Compiler.Types.Program
