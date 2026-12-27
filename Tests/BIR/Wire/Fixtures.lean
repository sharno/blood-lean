import Blood.Compiler.BIR.Wire.Module
import Blood.Compiler.BIR.Wire.Transport

namespace Blood.Compiler.BIR.Wire.Tests
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Exact native linker output transported through the test runner. -/
def input := include_str "Modules.hex"

/-- The complete set in probe order. -/
def names : List String :=
  ["constant", "sum", "gap", "clampedTriple", "limitedShift", "twiceRead",
    "readAhead", "cubic", "rotateMix", "residue", "twiceDiv", "distance"]

/-- The full native transcript, independently decoded in the kernel. -/
theorem all_parsed :
    (artifacts input).any (fun rows =>
      rows.map Artifact.name == names &&
      rows.all fun a => (decode .library a.bytes).isSome) = true := by decide +kernel

end Blood.Compiler.BIR.Wire.Tests
