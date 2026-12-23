import Tests.Types.Source
import Blood.Compiler.Types.Program.Children
import Blood.Compiler.Types.Program.Replace

namespace Blood.Compiler.Types.Tests
open Surface.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

theorem child_source :
    Surface.parse (excerpt rawchildren 17 29) = some Program.child.erase := by
  decide +kernel

theorem children_source :
    Surface.parse (excerpt rawchildren 32 38) = some Program.children.erase := by
  decide +kernel

theorem replace_source :
    Surface.parse (excerpt rawchildren 42 56) = some Program.replace.erase := by
  decide +kernel

theorem stored_source :
    Surface.parse (excerpt rawchildren 61 67) = some Program.stored.erase := by
  decide +kernel

end Blood.Compiler.Types.Tests
