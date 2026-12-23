import Tests.Signature.Compact
import Blood.Compiler.Signature.Vector.Execute
import Blood.Compiler.Signature.Compact.Length

namespace Blood.Compiler.Signature.Tests
open Surface.Tests Code
open Overlap (Key)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The source-checked interpreter for both choices of through. -/
def compactPaths (m : Mode) (ps : List ParamPath) (sorter := Vector.sortBy) :
    Option (List ParamPath) := do
  let (out, _, _) ← (Vector.compact .paths).execute (excerpt source 145 164)
    (Vector.runtime eqStep queries sorter {}) ps.length (Vector.args (.paths m) ps [])
  return out

/-- Both mutated vectors escape the source-checked storage call. -/
def compactStorage (ps held : List ParamPath) (sorter := Vector.sortBy) : Option Origins := do
  let (out, loans, _) ← (Vector.compact .storage).execute (excerpt source 170 195)
    (Vector.runtime eqStep queries sorter {}) ps.length (Vector.args (.storage held) ps [])
  return ⟨out, loans⟩

variable {sorter : Vector.Sorter} {ps held : List ParamPath}

theorem queries_order : Ordered queries := lookup_order checkedPosition

theorem compact_paths_eq (ok : Vector.Sorts sorter) (m : Mode) (cap : ps.length < 2^64) :
    compactPaths m ps sorter = some (Compact.normalize m ps).kept := by
  rw [compactPaths, Prove.Source.Typed.Control.Routine.execute_eq
    (fn := Vector.compact .paths) compact_paths_source,
    Vector.exec_compact (.paths m) queries_order ok ps
      (by simpa [Vector.Job.reserved] using cap)]
  rfl

theorem compact_storage_eq (ok : Vector.Sorts sorter) (cap : held.length + ps.length < 2^64) :
    compactStorage ps held sorter =
      some ⟨(Compact.normalize .plain ps).kept, held ++ (Compact.normalize .plain ps).moved⟩ := by
  rw [compactStorage, Prove.Source.Typed.Control.Routine.execute_eq
    (fn := Vector.compact .storage) compact_storage_source,
    Vector.exec_compact (.storage held) queries_order ok ps cap]
  rfl

/-- Any sorted permutation gives the same result. All original paths
are covered and every kept entry is an actual input. -/
theorem compact_exact (m : Mode) (cap : ps.length < 2^64) :
    ∃ out, compactPaths m ps = some out ∧ Canonical m out ∧ Represents m ps out := by
  have spec := Compact.normalize_ok m ps
  exact ⟨_, compact_paths_eq Vector.replay_sorts m cap, spec.canonical, spec.represents⟩

/-- Promotion preserves the original held vector as an exact prefix,
including its order and multiplicities. -/
theorem promote_exact (cap : held.length + ps.length < 2^64) :
    ∃ out promoted, compactStorage ps held = some ⟨out, held ++ promoted⟩ ∧
      Canonical .plain out ∧ Represents .plain ps out ∧
      (∀ p, p ∈ promoted ↔ p ∈ ps ∧ p ∉ out) ∧ out.length + promoted.length ≤ ps.length := by
  have spec := Compact.normalize_ok .plain ps
  exact ⟨_, _, compact_storage_eq Vector.replay_sorts cap, spec.canonical, spec.represents,
    spec.promoted, Compact.normalize_length _ _⟩

/-- Composition in the order used by sg_note_sources. -/
def clean (rows : Origins) : Option Origins := do
  let intermediate ← compactStorage rows.storage rows.held
  return ⟨intermediate.storage, ← compactPaths .through intermediate.held⟩

theorem clean_eq (rows : Origins) (fit : rows.held.length + rows.storage.length < 2^64) :
    clean rows = some rows.clean := by
  have bound := Compact.normalize_length .plain rows.storage
  have space : (rows.held ++ (Compact.normalize .plain rows.storage).moved).length < 2^64 := by
    rw [List.length_append]
    omega
  rw [clean, compact_storage_eq Vector.replay_sorts fit]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [compact_paths_eq Vector.replay_sorts .through space]
  rfl

end Blood.Compiler.Signature.Tests
