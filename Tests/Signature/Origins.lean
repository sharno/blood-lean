import Tests.Signature.Partitions
import Blood.Compiler.Signature.Sources.Program.Single
import Blood.Compiler.Signature.Sources.Program.Ceiling

namespace Blood.Compiler.Signature.Tests
open Surface.Tests
open Sources
open Overlap (Key)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

open Prove.Source.Typed.Control (Routine)

/-- Execute the actual five-arm declaration and return its mutable parameters. -/
def classify (x : Origin) (g : Groups) : Option Groups := do
  let (_, storage, held, slots, captures, services, ()) ←
    Program.classify.execute (excerpt source 288 296) (Program.runtime queries {}) 0
      (Program.arguments x g)
  return ⟨⟨storage, held⟩, slots, captures, services⟩

/-- The procedure table for the two collection passes and all compactions. -/
def partitions (sorter : Vector.Sorter) : Program.Imports where
  distribute := classify
  storage := fun row => compactStorage row.storage row.held sorter
  paths := fun m ps => compactPaths m ps sorter

variable {sorter : Vector.Sorter}

theorem linked_partitions (ok : Vector.Sorts sorter) : Program.Linked (partitions sorter) := by
  constructor
  · intro x g fits
    change classify x g = _
    rw [classify, Routine.execute_eq (fn := Program.classify) classify_syntax,
      Program.exec_classify x g fits]
    rfl
  · intro g fits
    exact compact_storage_eq ok fits
  · intro m ps fits
    exact compact_paths_eq ok m fits

/-- The real batch procedure including its empty-input fast path. -/
def mergeOrigins (xs ys : List Origin) (sorter := Vector.sortBy) : Option (List Origin) := do
  let (out, _, ()) ← Program.merge.execute (excerpt source 258 280)
    (Program.runtime queries (partitions sorter)) 0 (xs, ys, ())
  return out

theorem merge_origins_eq (ok : Vector.Sorts sorter) (xs ys : List Origin)
    (fits : xs.length + ys.length < 2^64) :
    mergeOrigins xs ys sorter = some (if ys = [] then xs else normalize (xs ++ ys)) := by
  rw [mergeOrigins, Routine.execute_eq (fn := Program.merge) merge_syntax,
    Program.exec_merge (linked_partitions ok) fits]
  rfl

/-- Singleton updates call the same parsed batch procedure. -/
def singletonCalls (sorter : Vector.Sorter) : Program.Imports where
  merge := fun xs ys => mergeOrigins xs ys sorter

theorem linked_single (ok : Vector.Sorts sorter) : Program.Single (singletonCalls sorter) := by
  intro xs x fits
  exact merge_origins_eq ok xs [x] fits

/-- Return only the updated first argument. -/
def addOrigin (xs : List Origin) (x : Origin) (sorter := Vector.sortBy) :
    Option (List Origin) := do
  let (out, _, ()) ← Program.add.execute (excerpt source 282 286)
    (Program.runtime queries (singletonCalls sorter)) 0 (xs, x, ())
  return out

theorem add_origin_eq (ok : Vector.Sorts sorter) (xs : List Origin) (x : Origin)
    (fits : xs.length + 1 < 2^64) (fixed : normalize xs = xs) :
    addOrigin xs x sorter = some (normalize (xs ++ [x])) := by
  rw [addOrigin, Routine.execute_eq (fn := Program.add) add_syntax,
    Program.exec_add (linked_single ok) xs x fits fixed]
  rfl

/-- Parameter-path conversion keeps the original order and duplicates. -/
def paramSources (xs : List ParamPath) :=
  Program.params.checked (excerpt source 314 318) (Program.runtime queries {}) 0 (xs, ())

theorem param_sources_eq (xs : List ParamPath) (fits : xs.length < 2^64) :
    paramSources xs = some (xs.map Origin.storage) := by
  rw [paramSources, Routine.checked_eq (fn := Program.params) params_syntax]
  exact Program.run_params xs fits

/-- Only parameter-relative origins are presented to this ceiling check. -/
def sourceCovers (pub : Origin) (x : Source) :=
  Program.covers.checked (excerpt ceiling 9 15) (Program.meaning queries)
    (pub, embed x, Program.param x, ())

theorem source_covers_eq (pub : Origin) (x : Source) :
    sourceCovers pub x = some (decide (Program.Allows pub x)) := by
  rw [sourceCovers, Prove.Source.Typed.Function.checked_eq (fn := Program.covers) covers_syntax]
  exact Program.run_covers queries_order.toLeaves pub x

end Blood.Compiler.Signature.Tests
