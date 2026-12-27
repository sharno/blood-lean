import Blood.Compiler.Infer.Intern.Source.Types

namespace Blood.Compiler.Infer.Intern.Source

/-- Only the structural hash is available before checking the source
of the other imports. Calling an unlinked function fails execution. -/
def base (hash : Hash) : Library where
  hash := hash
  find := fun _ _ => none
  probe := fun _ _ _ => none
  place := fun _ _ => none
  grow := fun _ _ _ => none
  sync := fun _ _ => none
  record := fun _ _ _ _ _ => none

/-- Assumptions on individual imports, discharged by their source
interpreters. A successful model call always yields a successful
source call within its checked arithmetic bounds. -/
def Places (lib : Library) : Prop :=
  ∀ {f : Frame} {id : TypeId} {bs : Buckets},
    id.index < 2^32 → Capacity f.buckets.length →
    f.placeAt id = some bs → lib.place f id = some bs

/-- The terminal slot matters even when the search misses. -/
def Probes (lib : Library) : Prop :=
  ∀ {ns : List Ty} {ix : Storage} {q : Key} {a : Answer},
    Capacity ix.buckets.length → (Frame.mk ns ix.hashes ix.buckets).probe q = some a →
    lib.probe ns ix q = some a

/-- Linear lookup does not consult the index. -/
def Finds (lib : Library) : Prop :=
  ∀ (ns : List Ty) (row : Ty), lib.find ns row = some (linear ns row)

end Blood.Compiler.Infer.Intern.Source
