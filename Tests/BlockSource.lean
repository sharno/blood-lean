import Tests.SurfaceGraph
import Blood.Prove.Blocks.Traversal
import Blood.Prove.Blocks.Contract

namespace Blood.Prove.Blocks.Tests
open Blood.Surface.Tests Blood.Surface

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-- All writes, both predecessor scans, the early exit and the
pre-test loop belong to the source checked by this equality. -/
theorem between_source :
    parse (excerpt kernel 7 32) = some (Between.program.declaration "dom_between_with") := by
  decide +kernel

/-- Concrete implementations of the two library contracts. -/
def library : Ops := ⟨Stamps.reserve, Order.byRank⟩

/-- For the exact source, no budget below the number of returned nodes
suffices. The vertex count is a sufficient upper bound. -/
theorem traversal {g : Query} {s : Scratch} (valid : g.Valid) (ready : s.stamps.Ready) :
    ∃ tag t, g.Complete tag t ∧ t.nodes.length ≤ g.count ∧
      ∀ fuel, Between.program.checked "dom_between_with" (excerpt kernel 7 32)
        library fuel (Between.inputs g s) =
        if t.nodes.length ≤ fuel then some (tag, Between.inputs g t) else none :=
  Between.correct between_source valid ready Stamps.reserve_fresh

/-- Fresh results are addressable at all valid vertices, and a previous
allocation can be reused for a different graph. -/
theorem reachability {g : Query} {s : Scratch} (valid : g.Valid) (ready : s.stamps.Ready) :
    ∃ tag t, Between.program.checked "dom_between_with" (excerpt kernel 7 32)
        library g.count (Between.inputs g s) = some (tag, Between.inputs g t) ∧
      t.stamps.Ready ∧ t.stack = [] ∧ t.nodes.Nodup ∧
      (∀ v, v ∈ t.nodes ↔ g.Between v) ∧
      (∀ v, t.stamps.cells[v]? = some tag ↔ g.Between v) ∧
      (∀ v, v < g.count → v < t.stamps.cells.length) := by
  obtain ⟨tag, t, post, enough, cost⟩ := traversal valid ready
  exact ⟨tag, t, (cost g.count).trans (ite_eq_left enough), post.ready, post.idle, post.once,
    post.found, post.marked, fun _ h => Nat.lt_of_lt_of_le h post.room⟩

private def cycle : Query := ⟨4, [0, 0, 2, 4, 6], [0, 3, 0, 1, 2, 3], some 0, 1⟩
private def start : Scratch := ⟨Stamps.cleared 0, [9], [8, 7]⟩
private def output (g : Query) (fuel : Nat) (s : Scratch := start) :=
  (g.run library fuel s).map fun pair => (pair.1, pair.2.stack, pair.2.nodes)

example : output cycle 3 = some (1, [], [3, 2, 1]) := by decide +kernel
example : output cycle 2 = none := by decide +kernel
example : output { cycle with stop := some 2 } 2 = some (1, [], [0, 3]) := by decide +kernel
example : output { cycle with target := 4 } 0 = some (1, [], []) := by decide +kernel
example : output { cycle with sources := [] } 4 = none := by decide +kernel

private def rollover : Scratch := ⟨⟨[1, 1], 0xfffffffe⟩, [], []⟩
private def repeats : Query := ⟨2, [0, 3, 3], [0, 0, 0], none, 0⟩
example : repeats.run library 1 rollover = some (1, ⟨⟨[1, 0], 2⟩, [], [0]⟩) := by decide +kernel
example : output { repeats with stop := some 0 } 0 rollover = some (1, [], []) := by decide +kernel

end Blood.Prove.Blocks.Tests
