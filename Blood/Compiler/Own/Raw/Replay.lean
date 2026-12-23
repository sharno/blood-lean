import Blood.Compiler.Own.Raw.Seed
import Blood.Compiler.Own.Intern.Export

namespace Blood.Compiler.Own.Raw
open Overlap (Key)
open Intern (Pool Found Base Request Index Well key base nextId)

/-- Before the checker materializes the final places, seed only the
original graph paths. Then supply the extra demands in allocation order. -/
def build (e : Export) : Option (State × State) := do
  let first ← State.empty.seed e.initial
  let last ← first.seed (e.cells.map Cell.addr)
  return (first, last)

/-- Check the vector and map implementation against the same exact
compiler columns as the logical replay. -/
def agreesWith (e : Export) : Bool :=
  (build e).any fun (first, last) =>
    decide (first.mapping <+: e.mapping) && last.pool.cells == e.cells && last.roots == e.roots &&
    last.mapping == first.mapping ++ (List.range e.cells.length).map Id.mk

/-- For every physically representable export, a successful logical
replay implies agreement of the concrete vectors and both cache paths.
No casts or column alignments are assumed in the requested result. -/
theorem matches_of_logical {e : Export} (ok : Intern.matchesExport e = true)
    (width : Intern.cost e.initial + Intern.cost (e.cells.map Cell.addr) < 2^32 - 1) :
    ∃ first last, build e = some (first, last) ∧
      first.mapping <+: e.mapping ∧ last.pool.cells = e.cells ∧ last.roots = e.roots ∧
      last.Aligned ∧ last.Accurate ∧ Well last.pool ∧
      last.mapping = first.mapping ++ (List.range e.cells.length).map Id.mk := by
  obtain ⟨ini, out, run, done, _, iniMap, cells, roots, indices, _, final⟩ := Intern.realization ok
  have len := Intern.seed_cost run
  rw [← State.empty_pool] at run
  have room : State.empty.pool.cells.length + Intern.cost e.initial < 2^32 - 1 := by
    rw [State.empty_pool]
    simp [Pool.empty]
    omega
  obtain ⟨first, one, start, align, good, map⟩ :=
    State.seed_refines (s := State.empty) rfl (by simp [State.Accurate, State.empty]) room run
  simp [State.empty] at map
  rw [← start] at done
  have space : first.pool.cells.length + Intern.cost (e.cells.map Cell.addr) < 2^32 - 1 := by
    rw [start]
    simp [Pool.empty] at len
    omega
  obtain ⟨last, two, equal, aligned, flags, answers⟩ :=
    State.seed_refines align good space done
  have ids := congrArg (List.map Id.mk) indices
  simp [Function.comp_def] at ids
  refine ⟨first, last, by simp [build, one, two], map.symm ▸ iniMap,
    ?_, ?_, aligned, flags, ?_, ?_⟩
  · rw [equal, cells]
  · change last.pool.roots = _
    rw [equal, roots]
  · rw [equal]
    exact final.well
  · rw [answers, ids]

end Blood.Compiler.Own.Raw
