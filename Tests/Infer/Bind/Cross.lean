import Tests.Infer.Fixtures
import Tests.Infer.Bind.Linked

namespace Blood.Compiler.Infer.Tests
open Fixtures (bindings)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem checked_bindings : bindings.all BindingSample.agrees = true := by decide +kernel

/-- A successful comparison certifies input well-formedness as well
as the exact error, mutable columns, stamps and queue. -/
theorem binding_exact (s : BindingSample) (checked : s.agrees = true) :
    bindVar s.before s.nodes s.variableId s.target = some s.expected ∧
      ∃ r k, Free s.before.arena s.variableId r k ∧ BindSpec s.nodes s.before r k s.target s.expected := by
  simp only [BindingSample.agrees, Bool.and_eq_true, decide_eq_true_eq, certify_iff,
    Option.any_eq_true] at checked
  obtain ⟨⟨valid, legal⟩, ⟨answer, post⟩, ran, agreement⟩ := checked
  obtain ⟨r, k, free⟩ := free_of_check valid.ready legal
  obtain ⟨result, after⟩ := agreement
  have exactRun : bindVar s.before s.nodes s.variableId s.target = some s.expected := by
    rw [bind_eq valid free.inside, ran, BindingSample.expected, ← result, ← after]
    cases answer <;> rfl
  exact ⟨exactRun, r, k, free, bind_spec valid free exactRun⟩

theorem native_binding {s : BindingSample} (member : s ∈ bindings) :
    bindVar s.before s.nodes s.variableId s.target = some s.expected :=
  (binding_exact s (List.all_eq_true.mp checked_bindings s member)).1

open Fixtures in
theorem binding_coverage : bindings.length = 13 ∧ (bindings.filter (·.failure.isSome)).length = 6 ∧
    aliasCycle.failure = some (.cycle ⟨0⟩ ⟨5⟩) ∧ indirectCycle.failure = some (.cycle ⟨2⟩ ⟨5⟩) ∧
    deepCycle.failure = some (.cycle ⟨3⟩ ⟨5⟩) ∧ resolvedCycle.failure = some (.cycle ⟨3⟩ ⟨6⟩) ∧
    bindMismatch.failure = some (.mismatch ⟨1⟩ ⟨2⟩) ∧
    bindMissing.failure = some (.mismatch ⟨1⟩ ⟨999⟩) ∧
    bindMismatch.before = bindMismatch.after ∧
    aliasCycle.before.arena = aliasCycle.after.arena ∧
    aliasCycle.before.scratch ≠ aliasCycle.after.scratch := by decide +kernel

open Fixtures in
/-- The two observed rollbacks restore the earlier journals and keep
the most recent scratch storage, including a failed call's marks. -/
theorem binding_rollbacks :
    let inside := bindPair.after.arena.table
    let outside := bindOutside.before.arena.table
    mark inside = some (inside.mark, indirectCycle.before.arena.table) ∧
    rollback resolvedCycle.after.arena.table inside.mark 1 = some resolvedHead.before.arena.table ∧
    resolvedCycle.after.scratch = resolvedHead.before.scratch ∧
    mark outside = some (outside.mark, bindMissing.before.arena.table) ∧
    rollback bindUnit.after.arena.table outside.mark 5 = some outside ∧
    bindUnit.after.scratch = bindOutside.before.scratch := by
  dsimp only
  rw [mark_eq _ (by decide), mark_eq _ (by decide), rollback_eq _ _ _ (by decide),
    rollback_eq _ _ _ (by decide)]
  decide +kernel

open Fixtures in
example : ({ bindMismatch with failure := none }).agrees = false ∧
    ({ bindPair with after.arena.table.undo := [] }).agrees = false ∧
    ({ bindChain with before.arena.table.rows.ranks := [8, 0, 0, 0] }).agrees = false ∧
    ({ resolvedCycle with failure := some (.cycle ⟨3⟩ ⟨1⟩) }).agrees = false := by decide +kernel

end Blood.Compiler.Infer.Tests
