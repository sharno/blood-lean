import Tests.Signature.Bounds
import Blood.Compiler.Signature.Code.At

namespace Blood.Compiler.Signature.Tests
open Surface.Tests Code
open Overlap (Key)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem atPos_source : Surface.parse (excerpt source 95 125) = some Code.atPos.erase := by
  rw [read_range 95 125 (by decide)]
  decide +kernel

end Blood.Compiler.Signature.Tests
