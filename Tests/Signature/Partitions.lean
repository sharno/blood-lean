import Tests.Signature.Effects
import Blood.Compiler.Signature.Sources.Program.Batch

namespace Blood.Compiler.Signature.Tests
open Surface.Tests
open Sources
open Overlap (Key)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem merge_syntax : Surface.parse (excerpt source 259 283) = some Program.merge.erase := by
  rw [read_range 259 283 (by decide)]
  decide +kernel

theorem add_syntax : Surface.parse (excerpt source 285 289) = some Program.add.erase := by
  rw [read_range 285 289 (by decide)]
  decide +kernel

theorem classify_syntax : Surface.parse (excerpt source 291 300) = some Program.classify.erase := by
  rw [read_range 291 300 (by decide)]
  decide +kernel

theorem params_syntax : Surface.parse (excerpt source 318 322) = some Program.params.erase := by
  rw [read_range 318 322 (by decide)]
  decide +kernel

theorem covers_syntax : Surface.parse (excerpt ceiling 9 15) = some Program.covers.erase := by
  decide +kernel

end Blood.Compiler.Signature.Tests
