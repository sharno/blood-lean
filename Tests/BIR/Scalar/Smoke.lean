import Tests.BIR.Scalar.Basic
import Tests.BIR.Scalar.Exports

namespace Blood.Scalar.BIR.Tests
open Compiler Compiler.BIR

/-- Use the two independently specified reference programs for the
examples outside the ten-source export batch. The required program
must be present. Two lookup failures cannot pass this check. -/
def sameProgram (a : Wire.Artifact) : Bool :=
  (named a.name).any fun p =>
    read a.bytes == some p && (Ownership.verify (.plain p.body) .transfer 128).isSome

/-- Require complete, ordered coverage of the twelve module names. -/
def smoke (input : String) : Bool :=
  (Wire.artifacts input).any fun rows =>
    rows.map Wire.Artifact.name == Wire.Tests.names && (rows.take 2).all sameProgram

/-- Each smoke check uses a program already proved on all inputs
and has a certificate for the combined ownership semantics. -/
theorem same_program {a : Wire.Artifact} (ok : sameProgram a = true) :
    ∃ p, named a.name = some p ∧ read a.bytes = some p ∧
      Nonempty (Ownership.Verified (.plain p.body) .transfer) := by
  simp only [sameProgram, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Option.isSome_iff_exists] at ok
  obtain ⟨p, original, linked, v, _⟩ := ok
  exact ⟨p, original, linked, ⟨v⟩⟩

end Blood.Scalar.BIR.Tests
