import Blood.Compiler.BIR.Wire.Layout
import Tests.BIR.Wire.Fixtures

namespace Blood.Compiler.BIR.Wire.Tests
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- The decoder and the compiler source must name the same envelope version. -/
theorem compiler_version :
    "pub const WIRE_VERSION: u8 = " ++ toString version ++ "\n" =
      include_str "../../../bridge/upstream/wire_version.blood" := by decide +kernel

/-- Every actual module has a checked layout, including the expected
export name from the outside of the transport. -/
theorem all_checked :
    (artifacts input).any (fun rows => rows.map Artifact.name == names &&
      rows.all fun row => (check .library row.bytes).any fun c =>
        c.program.names == [(c.program.entry, row.name)] &&
        c.program.target == "x86_64-unknown-linux-gnu") = true := by decide +kernel

end Blood.Compiler.BIR.Wire.Tests
