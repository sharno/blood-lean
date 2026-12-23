import Tests.Signature.Insert
import Blood.Compiler.Signature.Vector.Program

namespace Blood.Compiler.Signature.Tests
open Surface.Tests Code
open Overlap (Key)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem compact_paths_source :
    Surface.parse (excerpt source 145 164) = some (Vector.compact .paths).erase := by
  rw [read_range 145 164 (by decide)]
  decide +kernel

theorem compact_storage_source :
    Surface.parse (excerpt source 170 195) = some (Vector.compact .storage).erase := by
  rw [read_range 170 195 (by decide)]
  decide +kernel

end Blood.Compiler.Signature.Tests
