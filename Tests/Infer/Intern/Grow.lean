import Blood.Compiler.Infer.Intern.Source.Grow
import Tests.Infer.Intern.Loops

namespace Blood.Compiler.Infer.Tests.Intern
open Blood.Compiler.Infer.Intern
open Blood.Compiler.Infer.Intern.Source
open Prove.Source.Typed (Function)
open Prove.Source.Typed.Control (Routine)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-- Pinned vector growth and redistribution. -/
def growText := include_str "../../../bridge/upstream/ty_ix_grow.blood"

theorem grow_syntax : Surface.parse growText = some Grow.code.erase := by decide +kernel

/-- Discard the two immutable arguments of the parsed grow procedure. -/
def resize (lib : Library) (ns : List Ty) (ix : Storage) (n : Nat) : Option Storage := do
  let (_, after, _, ()) ← Grow.code.execute growText (runtime lib) 29 (ns, ix, n, ())
  return after

/-- The new import calls the already linked placement loop. -/
def rehash (hash : Hash) : Library := { search hash with grow := resize (search hash) }

theorem rehash_grows (hash : Hash) : Grows (rehash hash) := by
  intro ns ix out n fits count ran
  change resize (search hash) ns ix n = _
  rw [resize, Routine.execute_eq grow_syntax, Grow.exec (search_places hash) fits count ran]
  rfl

end Blood.Compiler.Infer.Tests.Intern
