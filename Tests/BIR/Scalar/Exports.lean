import Blood.Scalar.BIR.Validate
import Tests.BIR.Wire.Fixtures
import Tests.Exports.Proof

namespace Blood.Scalar.BIR.Tests
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open Compiler Compiler.BIR

/-- The two basic probes precede the exact ten source exports. -/
def libraryRows (input : String) : Option (List Wire.Artifact) := do
  let constant :: sum :: rows ← Wire.artifacts input | none
  guard (constant.name = "constant" ∧ sum.name = "sum")
  return rows

/-- The pinned library artifacts. -/
def modules := libraryRows Wire.Tests.input

theorem batch {files : Batch.Files} {input : String}
    (ok : (libraryRows input).any (validate ⟨128, 32, 64⟩ files) = true) :
    ∃ rows ts, libraryRows input = some rows ∧ Certified ⟨128, 32, 64⟩ files rows ts := by
  rw [Option.any_eq_true] at ok
  obtain ⟨rows, got, accepted⟩ := ok
  obtain ⟨ts, checked⟩ := certified accepted
  exact ⟨rows, ts, got, checked⟩

/-- The aggregate proof covers the full source file and byte payloads
as well as the graphs and the exact selected LLVM text. -/
theorem exports :
    ∃ rows ts, modules = some rows ∧ Certified ⟨128, 32, 64⟩ Exports.files rows ts :=
  batch (input := Wire.Tests.input) (by decide +kernel)

/-- The unified ownership analysis also checks the two basic probes. -/
theorem ownership :
    (Wire.artifacts Wire.Tests.input).any (fun rows => rows.map Wire.Artifact.name == Wire.Tests.names &&
      rows.all fun a => (read a.bytes).any fun p => a.name == p.name &&
        (Ownership.verify (.plain p.body) .transfer 128).isSome) = true := by decide +kernel

end Blood.Scalar.BIR.Tests
