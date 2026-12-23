import Tests.Signature.Compaction
import Blood.Compiler.Signature.Note.Program

namespace Blood.Compiler.Signature.Tests
open Surface.Tests Code
open Overlap (Key)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem note_source :
    Surface.parse (excerpt source 198 198) = some (Note.wrapper .plain).erase := by
  rw [read_range 198 198 (by decide)]
  decide +kernel

theorem note_change_source :
    Surface.parse (excerpt source 202 202) = some (Note.wrapper .through).erase := by
  rw [read_range 202 202 (by decide)]
  decide +kernel

theorem note_in_source :
    Surface.parse (excerpt source 203 239) = some Note.noteIn.erase := by
  rw [read_range 203 239 (by decide)]
  decide +kernel

end Blood.Compiler.Signature.Tests
