import Tests.Signature.Effects
import Blood.Compiler.Signature.Sources.Program.Batch

namespace Blood.Compiler.Signature.Tests
open Surface.Tests
open Sources
open Overlap (Key)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem merge_syntax : Surface.parse (excerpt source 258 280) = some Program.merge.erase := by
  rw [read_range 258 280 (by decide)]
  decide +kernel

theorem add_syntax : Surface.parse (excerpt source 282 286) = some Program.add.erase := by
  rw [read_range 282 286 (by decide)]
  decide +kernel

theorem classify_syntax : Surface.parse (excerpt source 288 296) = some Program.classify.erase := by
  rw [read_range 288 296 (by decide)]
  decide +kernel

theorem params_syntax : Surface.parse (excerpt source 314 318) = some Program.params.erase := by
  rw [read_range 314 318 (by decide)]
  decide +kernel

theorem covers_syntax : Surface.parse (excerpt ceiling 9 15) = some Program.covers.erase := by
  decide +kernel

end Blood.Compiler.Signature.Tests
