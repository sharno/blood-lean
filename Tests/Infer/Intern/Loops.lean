import Blood.Compiler.Infer.Intern.Source.Links
import Blood.Compiler.Infer.Intern.Source.Place
import Blood.Compiler.Infer.Intern.Source.Probe
import Tests.Infer.Intern.Linear

namespace Blood.Compiler.Infer.Tests.Intern
open Blood.Compiler.Infer.Intern
open Blood.Compiler.Infer.Intern.Source
open Prove.Source.Typed (Function)
open Prove.Source.Typed.Control (Routine)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-- Pinned loop returning the terminal bucket on both outcomes. -/
def probeText := include_str "../../../bridge/upstream/ty_ix_probe.blood"

/-- Pinned loop mutating the bucket vector on a miss. -/
def placeText := include_str "../../../bridge/upstream/ty_ix_place.blood"

theorem probe_syntax : Surface.parse probeText = some Probe.code.erase := by decide +kernel

theorem place_syntax : Surface.parse placeText = some Place.code.erase := by decide +kernel

/-- Probe and return both fields after checking the entire body. -/
def probe (lib : Library) (ns : List Ty) (ix : Storage) (q : Key) : Option Answer :=
  Probe.code.checked probeText (runtime lib) ix.buckets.length (ns, ix, q.node, q.hash, ())

/-- Project the single mutable parameter of the parsed placement procedure. -/
def insert (lib : Library) (f : Frame) (id : TypeId) : Option Buckets := do
  let (_, _, bs, _, ()) ← Place.code.execute placeText (runtime lib) f.buckets.length
    (f.nodes, f.hashes, f.buckets, id.index, ())
  return bs

/-- Only the three parsed search and placement routines are linked. -/
def search (hash : Hash) : Library :=
  { base hash with
    find := findRow (base hash)
    probe := probe (base hash)
    place := insert (base hash) }

theorem search_finds (hash : Hash) : Finds (search hash) := findRow_eq (base hash)

theorem search_probes (hash : Hash) : Probes (search hash) := by
  intro ns ix q a cap ran
  change probe (base hash) ns ix q = _
  rw [probe, Routine.checked_eq probe_syntax]
  exact Probe.run (base hash) ix.indexed (f := ⟨ns, ix.hashes, ix.buckets⟩) cap ran

theorem search_places (hash : Hash) : Places (search hash) := by
  intro f id bs fits cap ran
  change insert (base hash) f id = _
  rw [insert, Routine.execute_eq place_syntax, Place.exec (base hash) fits cap ran]
  rfl

end Blood.Compiler.Infer.Tests.Intern
