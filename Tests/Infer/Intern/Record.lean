import Blood.Compiler.Infer.Intern.Source.Record
import Tests.Infer.Intern.Sync

namespace Blood.Compiler.Infer.Tests.Intern
open Blood.Compiler.Infer.Intern
open Blood.Compiler.Infer.Intern.Source
open Prove.Source.Typed (Function)
open Prove.Source.Typed.Control (Routine)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-- Pinned publication of a new hashed row. -/
def recordText := include_str "../../../bridge/upstream/ty_ix_record_hashed.blood"

theorem record_syntax : Surface.parse recordText = some Record.code.erase := by decide +kernel

/-- Return the receiver after executing the parsed branch. -/
def publish (lib : Library) (ns : List Ty) (ix : Storage) (h : UInt64) (slot idx : Nat) : Option Storage := do
  let (_, out, _, _, _, ()) ← Record.code.execute recordText (runtime lib) 0 (ns, ix, h, slot, idx, ())
  return out

/-- All imports needed by the borrowed interner are now source checked. -/
def linked (hash : Hash) : Library :=
  { rehash hash with sync := synchronize (rehash hash), record := publish (rehash hash) }

theorem linked_sync (hash : Hash) : Sync.Linked (linked hash) := synchronize_eq hash

theorem linked_record (hash : Hash) : Record.Linked (linked hash) := by
  intro ns ix out h slot idx fits length bound inside ran
  change publish (rehash hash) ns ix h slot idx = _
  rw [publish, Routine.execute_eq record_syntax,
    Record.exec (rehash_grows hash) 0 fits length bound inside ran]
  rfl

end Blood.Compiler.Infer.Tests.Intern
