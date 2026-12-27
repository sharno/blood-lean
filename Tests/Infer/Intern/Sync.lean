import Blood.Compiler.Infer.Intern.Source.Sync
import Tests.Infer.Intern.Grow

namespace Blood.Compiler.Infer.Tests.Intern
open Blood.Compiler.Infer.Intern
open Blood.Compiler.Infer.Intern.Source
open Prove.Source.Typed (Function)
open Prove.Source.Typed.Control (Routine)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-- The public threshold is checked independently of its uses. -/
def cutoff := include_str "../../../bridge/upstream/ty_ix_limit.blood"

/-- Pinned index synchronization. -/
def syncText := include_str "../../../bridge/upstream/ty_ix_sync.blood"

theorem cutoff_eq : cutoff = "pub const TY_INTERN_LINEAR_LIMIT: u64 = " ++ toString linearLimit ++ "\n" := by
  decide +kernel

theorem sync_syntax : Surface.parse syncText = some Sync.code.erase := by decide +kernel

/-- Convert the exact source bit to one of the two lookup modes. -/
def synchronize (lib : Library) (ns : List Ty) (ix : Storage) : Option (Mode × Storage) := do
  let (hashed, _, out, ()) ← Sync.code.checkedMut syncText (runtime lib) 0 (ns, ix, ())
  return (if hashed then .hashed else .scan, out)

theorem synchronize_eq (hash : Hash) :
    Sync.Linked { rehash hash with sync := synchronize (rehash hash) } := by
  rintro ns ix ⟨mode, out⟩ fits ok ran
  change synchronize (rehash hash) ns ix = _
  rw [synchronize, Routine.checkedMut_eq sync_syntax,
    Sync.run (rehash_grows hash) (search_places hash) 0 fits ok ran]
  cases mode <;> rfl

end Blood.Compiler.Infer.Tests.Intern
