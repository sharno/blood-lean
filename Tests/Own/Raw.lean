import Blood.Compiler.Own.Raw.Links
import Tests.Own.Intern

namespace Blood.Compiler.Own.Tests
open Raw

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Ensure the ordinal bound applies to every replay, even if no
requests get deduplicated. -/
def width (e : Export) : Nat := Intern.cost e.initial + Intern.cost (e.cells.map Cell.addr)

theorem physical_bound : (Fixtures.tables.map width).max? = some 28 := by decide +kernel

private theorem enough : Fixtures.tables.all (fun e => decide (width e < 2^32 - 1)) = true := by
  decide +kernel

/-- Replay initial and supplemental paths through the sparse vectors
and the child map. Numbering the result with the checked source gives
the compiler's entire timestamp vector, and its queries agree on
every pair of allocated ids. -/
theorem physical {e : Export} (mem : e ∈ Fixtures.tables) (prior : Id → Stamp) :
    ∃ first last rows, build e = some (first, last) ∧
      first.mapping <+: e.mapping ∧ last.pool.cells = e.cells ∧ last.roots = e.roots ∧
      Ordered first.paths ∧ Ordered last.paths ∧ last.Aligned ∧ last.Accurate ∧ Intern.Well last.pool ∧
      last.mapping = first.mapping ++ (List.range e.cells.length).map Id.mk ∧
      (Euler.run traversal ⟨last.pool.cells, last.roots, prior⟩).map Euler.Tree.rows = some rows ∧
      rows.map Row.stamp = e.times ∧
      ∀ {a b : Id} {x y : Cell}, last.pool.cells[a.index]? = some x →
        last.pool.cells[b.index]? = some y →
        compare rows a b = some (decide (x.addr.Covers y.addr), x.addr.alias y.addr) := by
  obtain ⟨first, last, built, init, cells, roots, align, tags, well, ids⟩ :=
    matches_of_logical (List.all_eq_true.mp reproduced _ mem)
      (of_decide_eq_true (List.all_eq_true.mp enough _ mem))
  obtain ⟨rows, run, times, pairs⟩ := all_tables mem prior
  obtain ⟨before, after⟩ := build_ordered built
  refine ⟨first, last, rows, built, init, cells, roots, before, after, align, tags, well,
    ids, ?_, times, ?_⟩
  · rw [cells, roots, run]
  · rw [cells]
    exact pairs

-- Sentinel bounds and sparse writes.
example : decode (UInt32.ofNat (2^32 - 2)) = some ⟨4294967294⟩ := by decide +kernel
example : decode (UInt32.ofNat (2^32 - 1)) = none := by decide +kernel
example : put [9] 4 1 = [9, missing, missing, missing, 1] := by decide +kernel
example : put [8, 6, 7] 1 2 = [8, 2, 7] := by decide +kernel

private def sparse : List Address :=
  [⟨.local 7, [.field 0, .deref]⟩, ⟨.temp 7, [.element]⟩,
    ⟨.arena 1, []⟩, ⟨.arena 3, []⟩, ⟨.local 7, [.field 0]⟩]

example : (State.empty.seed sparse).map State.mapping = some [⟨2⟩, ⟨4⟩, ⟨5⟩, ⟨5⟩, ⟨1⟩] := by
  decide +kernel

example : (State.empty.seed sparse).map (fun s => s.paths.map Path.root) =
    some [.local 7, .local 7, .local 7, .temp 7, .temp 7, .arena 1] := by decide +kernel

example : (State.empty.seed sparse).map (fun s => s.paths.map Path.up) =
    some [none, some ⟨0⟩, some ⟨1⟩, none, some ⟨3⟩, none] := by decide +kernel

example : agreesWith Fixtures.framePairLiteral1 = true := by decide +kernel

end Blood.Compiler.Own.Tests
