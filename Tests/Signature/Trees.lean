import Tests.SurfaceCache
import Tests.Signature.Source

namespace Blood.Compiler.Signature.Tests
open Surface.Tests

open Lean Elab Term in
/-- Propose every tree in the selected region. -/
elab "signatureTrees%" : term => quoteTrees (read source) pathSites

private def proposed : Parsed := signatureTrees%

private def keys := pathSites.map (fun s => (s.first, s.last))

/-- A reusable syntax tree for the specified source lines. -/
def tree (first last : Nat) := proposed.lookup (first, last)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem parsed : keys.all (parses source proposed) = true := by decide +kernel

theorem read_range (first last : Nat) (known : (first, last) ∈ keys) :
    Surface.parse (excerpt source first last) = tree first last := parsed_at parsed known

end Blood.Compiler.Signature.Tests
