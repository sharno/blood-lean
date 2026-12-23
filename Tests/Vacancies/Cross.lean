import Tests.Vacancies.Checked
import Tests.Vacancies.Identity

namespace Blood.Compiler.Own.Vacancies.Tests
open Fixtures
open Dataflow (Before Certificate)

variable {t : Snapshot} {c : Certificate Instruction (List Row)}
  {v : Site} {op : OpId} {a : Answer} {trace : List Instruction}

/-- The exact source function, including its new cursor, gives the result
observed in the compiler on every visit. -/
theorem source_store (ok : t.Checked c) (path : Before c.graph trace (.store v op a)) :
    ∃ xs, Covers xs (replay (trace.map Instruction.event)) ∧
      fill t.paths.bindings t.paths.mapping t.names v.place xs =
        some (a.refill, (refill xs v.slot).2) ∧ a = answer a.refill := by
  obtain ⟨xs, room, cov, rfl⟩ := ok.store path
  exact ⟨xs, cov, fill_exact ok.fits (ok.address path) xs room, rfl⟩

/-- The source join reports no change on each reached edge. The target row
can be surrounded by arbitrary other blocks. -/
theorem source_edge (ok : t.Checked c) {i j : Nat} {b : Dataflow.Block Instruction} {xs : List Row}
    (read : c.graph.blocks[i]? = some b) (reachedBlock : c.state i = some xs)
    (link : j ∈ b.next) (before after : List (List Row)) :
    ∃ ys, c.state j = some ys ∧ updateBlock (before ++ ys :: after) before.length
      (b.code.foldl Snapshot.analysis.step xs) false = some (false, before ++ ys :: after) := by
  have edge := (Certificate.row_checked ok.exactRows read reachedBlock).2 j link
  simp only [Certificate.includes, Option.any_eq_true, Snapshot.checker, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at edge
  obtain ⟨ys, hit, room, stable⟩ := edge
  refine ⟨ys, hit, ?_⟩
  rw [reached _ _ _ _ room, stable]
  simp

/-- Every store has both a non-vacuous characterization of the decision
and a link to the source-level execution on its actual incoming state. -/
theorem compiler_store (mem : t ∈ graphs) (decoded : t.decode = some c)
    (atStore : Snapshot.Reported c.graph (.store v op a)) :
    (a.action = .intoEmpty ↔ ∀ prior, Before c.graph prior (.store v op a) →
       emptyAt (prior.map Instruction.event) v.slot = true) ∧
    (a.action = .replaceOld ↔ ∃ prior, Before c.graph prior (.store v op a) ∧
       emptyAt (prior.map Instruction.event) v.slot = false) ∧
    ∃ xs, fill t.paths.bindings t.paths.mapping t.names v.place xs =
      some (a.refill, (refill xs v.slot).2) ∧ a = answer a.refill := by
  obtain ⟨other, ok⟩ := checked mem
  obtain rfl := Option.some.inj (ok.decoded.symm.trans decoded)
  obtain ⟨_, path, _⟩ := ok.witness atStore
  obtain ⟨xs, _, fn, ans⟩ := source_store ok.toChecked path
  exact ⟨ok.iff_all_paths atStore, ok.occupied_path atStore, xs, fn, ans⟩

/-- Refuse a compiler row that is conservative on every edge but fabricates
an occupied alternative. It passes the inclusion check alone. -/
private def weakened : Snapshot :=
  ⟨swap.paths, swap.names, 0,
    [⟨.reached [], [.remove 4 ⟨1⟩ ⟨1⟩], [1]⟩,
     ⟨.reached [⟨⟨⟨⟨4⟩, [⟨1⟩]⟩, ⟨1⟩, ⟨1⟩⟩, true⟩],
       [.store 8 ⟨10⟩ ⟨false, .replaceOld⟩], []⟩]⟩

example : weakened.check = true ∧ weakened.audit = false := by decide +kernel

/-- An empty alternative has an edge to a block incorrectly tagged definite. -/
private def unsound : Snapshot :=
  ⟨swap.paths, swap.names, 0,
    [⟨.reached [], [], [1]⟩,
     ⟨.reached [⟨⟨⟨⟨4⟩, [⟨1⟩]⟩, ⟨1⟩, ⟨1⟩⟩, false⟩],
       [.store 8 ⟨10⟩ ⟨true, .intoEmpty⟩], []⟩]⟩

example : unsound.check = false := by decide +kernel

example : (Snapshot.mk swap.paths swap.names 0 [⟨.reached [], [], [1]⟩]).check = false := by
  decide +kernel

example : (Snapshot.mk swap.paths swap.names 0
    [⟨.reached [], [], [1]⟩, ⟨.unseen, [], []⟩]).check = false := by decide +kernel

example : (Snapshot.mk swap.paths swap.names 0
    [⟨.reached [], [], []⟩, ⟨.unseen, [.store 8 ⟨10⟩ ⟨true, .intoEmpty⟩], []⟩]).audit =
      false := by decide +kernel

example : (Snapshot.mk swap.paths [] swap.entry swap.blocks).check = false := by decide +kernel

/-- Detect a dropped or empty export even if all remaining rows still validate. -/
theorem batch : graphs = [swap, straight, both, thenOnly, elseOnly, splitSlots, fixedBoth,
    overLoop, refillLoop, takeLoop, narrow, sign, widen] := rfl

/-- Keep counts independent of the positive and negative decisions. -/
theorem coverage :
    let blocks := graphs.flatMap Snapshot.blocks
    let ops := blocks.flatMap Boundary.code
    blocks.length = 59 ∧ (ops.filter (fun i => i matches .remove ..)).length = 16 ∧
      (ops.filter (fun i => i matches .store ..)).length = 15 := by decide +kernel

end Blood.Compiler.Own.Vacancies.Tests
