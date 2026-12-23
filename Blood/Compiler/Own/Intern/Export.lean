import Blood.Compiler.Own.Intern.Root
import Blood.Compiler.Own.Export

namespace Blood.Compiler.Own
open Overlap (Key aliases)
namespace Intern

/-- Replay domain seeding on the actual CFG inputs. The remaining
keys are supplied in allocation order. Duplicates, including every
seeded prefix, must be cache hits. This checks which ids were used and
the full final adjacency, without assuming a policy for the additional
paths demanded after seeding. -/
def replay (e : Export) : Option (Batch × Batch) := do
  let initial ← seed Pool.empty e.initial
  let final ← seed initial.pool (e.cells.map Cell.addr)
  return (initial, final)

/-- Check the declared answer vector as well as the whole final table. -/
def matchesExport (e : Export) : Bool :=
  (replay e).any fun (initial, final) =>
    decide (e.initial <+: e.cfg) && decide (initial.answers <+: e.mapping) &&
    final.pool.cells == e.cells &&
    final.pool.roots == e.roots && final.answers.map Id.index == List.range e.cells.length

theorem realization {e : Export} (ok : matchesExport e = true) :
    ∃ initial final, seed Pool.empty e.initial = some initial ∧
      seed initial.pool (e.cells.map Cell.addr) = some final ∧
      e.initial <+: e.cfg ∧ initial.answers <+: e.mapping ∧ final.pool.cells = e.cells ∧ final.pool.roots = e.roots ∧
      final.answers.map Id.index = List.range e.cells.length ∧
      Complete Pool.empty e.initial initial ∧ Complete initial.pool (e.cells.map Cell.addr) final := by
  obtain ⟨initial, run, first⟩ := Well.empty.seed e.initial
  obtain ⟨final, done, last⟩ := first.well.seed (e.cells.map Cell.addr)
  simp only [matchesExport, replay, run, done, Option.bind_eq_bind, Option.bind_some,
    pure, Option.any_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  exact ⟨initial, final, run, done, ok.1.1.1.1, ok.1.1.1.2, ok.1.1.2, ok.1.2, ok.2, first, last⟩

end Intern
end Blood.Compiler.Own
