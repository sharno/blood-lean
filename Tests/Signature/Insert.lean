import Tests.Signature.Queries
import Blood.Compiler.Signature.Vector.Meaning

namespace Blood.Compiler.Signature.Tests
open Surface.Tests Code
open Overlap (Key)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem insertAt_source : Surface.parse (excerpt source 139 142) = some Vector.insertAt.erase := by
  rw [read_range 139 142 (by decide)]
  decide +kernel

/-- Call the wrapper and retain the new vector only if it consumed
the owned parameter and left its position unchanged. -/
def checkedInsert (ps : List ParamPath) (i : Nat) (p : ParamPath) : Option (List ParamPath) := do
  let (result, j, none, _) ← Vector.insertAt.execute (excerpt source 139 142)
    (Vector.runtime eqStep queries Vector.sortBy {}) 0 (ps, i, some p, ()) | none
  if i = j then return result else none

theorem insert_exact (ps : List ParamPath) (i : Nat) (p : ParamPath)
    (within : i ≤ ps.length) (fits : ps.length + 1 < 2^64) :
    checkedInsert ps i p = some (ps.take i ++ p :: ps.drop i) := by
  rw [checkedInsert, Prove.Source.Typed.Control.Routine.execute_eq
    (fn := Vector.insertAt) insertAt_source, Vector.exec_insert _ _ _ _ _ _ _ within fits]
  simp

end Blood.Compiler.Signature.Tests
