import Tests.Signature.Origins
import Blood.Compiler.Signature.Sources.Program.Within

namespace Blood.Compiler.Signature.Tests
open Surface.Tests
open Sources
open Overlap (Key)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Interpret one checked singleton call per discovery. -/
def discover (start xs : List Origin) (sorter := Vector.sortBy) :=
  xs.foldlM (fun row x => addOrigin row x sorter) start

variable {sorter : Vector.Sorter} {start xs ys : List Origin}

theorem discover_eq (ok : Vector.Sorts sorter) (fits : start.length + xs.length < 2^64)
    (fixed : normalize start = start) :
    discover start xs sorter = some (normalize (start ++ xs)) := by
  induction xs generalizing start with
  | nil => simp [discover, fixed]
  | cons x xs ih =>
    rw [List.length_cons] at fits
    rw [discover, List.foldlM_cons, add_origin_eq ok start x (by omega) fixed]
    have cap : (normalize (start ++ [x])).length + xs.length < 2^64 := by
      have bound := normalize_length (start ++ [x])
      rw [List.length_append, List.length_singleton] at bound
      omega
    have tail := ih cap (normalize_twice _)
    rw [normalize_merge, List.append_assoc, List.singleton_append] at tail
    exact tail

private theorem empty_row : normalize [] = [] := by
  simpa using normalize_length []

/-- Starting from an empty row, the parsed procedures compute the
same partitions and marker regardless of input multiplicity and order. -/
theorem batches_agree (ok : Vector.Sorts sorter)
    (first : xs.length < 2^64) (second : ys.length < 2^64) (same : Equivalent xs ys) :
    discover [] xs sorter = some (normalize xs) ∧ mergeOrigins [] ys sorter = some (normalize xs) := by
  rw [discover_eq ok (by simpa) empty_row, merge_origins_eq ok [] ys (by simpa),
    List.nil_append, List.nil_append, canonical same]
  cases ys <;> simp [empty_row]

theorem merge_preserves (ok : Vector.Sorts sorter) (fits : xs.length + ys.length < 2^64)
    (fixed : normalize xs = xs) :
    ∃ out, mergeOrigins xs ys sorter = some out ∧ (Groups.collect out).Normal ∧
      out.length ≤ xs.length + ys.length ∧
      (∀ o ∈ xs ++ ys, Preserved out o) ∧
      (∀ pub, Program.Within out (normalize pub) ↔ Program.Within (xs ++ ys) pub) := by
  refine ⟨normalize (xs ++ ys), ?_, ?_, ?_, fun _ mem => preserved mem,
    Program.within_normalize _⟩
  · rw [merge_origins_eq ok xs ys fits]
    split
    next h => simp [h, fixed]
    next => rfl
  · rw [collect_normalize]
    exact Groups.normal _
  · simpa using normalize_length (xs ++ ys)

/-- A source-level statement of the parameter ceiling comparison. -/
def accepted (xs pub : List Origin) : Prop :=
  ∀ x : Source, embed x ∈ xs → ∃ bound ∈ pub, sourceCovers bound x = some true

theorem accepted_iff (xs pub : List Origin) : accepted xs pub ↔ Program.Within xs pub := by
  simp only [accepted, source_covers_eq, Option.some.injEq, decide_eq_true_iff, Program.Within]

/-- Both a compiled summary and its published bound can be built by
incremental source updates without changing the caller's decision. -/
theorem discovery_ceiling (ok : Vector.Sorts sorter)
    (first : xs.length < 2^64) (second : ys.length < 2^64) :
    ∃ result published, discover [] xs sorter = some result ∧
      discover [] ys sorter = some published ∧
      (accepted result published ↔ accepted xs ys) := by
  refine ⟨_, _, (batches_agree ok first first (fun _ => Iff.rfl)).1,
    (batches_agree ok second second (fun _ => Iff.rfl)).1, ?_⟩
  rw [accepted_iff, accepted_iff, Program.within_normalize]

/-- The marker is emitted once after all ordinary origins. An empty batch
must preserve the original row even when that row is not normalized. -/
theorem copied_read_only :
    mergeOrigins [.copiedReadOnly] [.storage ⟨1, []⟩, .copiedReadOnly] =
        some [.storage ⟨1, []⟩, .copiedReadOnly] ∧
    mergeOrigins [] [.copiedReadOnly, .copiedReadOnly] = some [.copiedReadOnly] ∧
    mergeOrigins [.copiedReadOnly, .copiedReadOnly] [] =
        some [.copiedReadOnly, .copiedReadOnly] ∧
    discover [] [.copiedReadOnly, .copiedReadOnly] = some [.copiedReadOnly] := by
  rw [merge_origins_eq Vector.replay_sorts _ _ (by decide),
    merge_origins_eq Vector.replay_sorts _ _ (by decide),
    merge_origins_eq Vector.replay_sorts _ _ (by decide),
    discover_eq Vector.replay_sorts (by decide) empty_row]
  decide +kernel

private theorem origin_widths : graphs.all (fun b => b.origins.flatten.all fun row =>
    decide (row.sources.length < 2^64)) = true := by decide +kernel

/-- Replay every published result row, including failure exits,
by both paths. A different discovery order and duplicates are allowed. -/
theorem reproduce_origins {b : Body} {row : ResultOrigin} (mem : b ∈ graphs)
    (entry : row ∈ b.origins.flatten) (fits : xs.length < 2^64)
    (same : Equivalent xs (row.sources.map embed)) :
    discover [] xs = some (row.sources.map embed) ∧
    mergeOrigins [] (row.sources.map embed) = some (row.sources.map embed) := by
  have cap : (row.sources.map embed).length < 2^64 := by
    rw [List.length_map]
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp origin_widths b mem) _ entry)
  have result := batches_agree Vector.replay_sorts fits cap same
  rw [canonical same, embed_normalize, (summaries mem .read).2 row entry] at result
  exact result

end Blood.Compiler.Signature.Tests
