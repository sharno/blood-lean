import Blood.Compiler.Infer.Zonk.Compose
import Tests.Infer.Unify.Sequence

namespace Blood.Compiler.Infer.Tests.Finalize
open Zonk
open Intern.Checker (Cache)

/-- Any sequence of checked source unifications may feed the batch
model. The same solutions still hold after every form of return,
including when an aggregate size check refuses a replacement. -/
theorem solve_and_close {σ : Type} {ns : List Ty} {s : Occurs.State} {ix : Cache σ}
    {flags : List Bool} {memo : Memo} {hash : Intern.Hash}
    (valid : Fresh.Valid ns s) (scope : Fresh.Scoped ns) (size : ns.length ≤ 2^32)
    (index : Intern.Attached hash ns ix.inner) (stamps : memo.Valid)
    (asked : InRange ns 0 flags) (layout : Layout σ) (sigs : Unify.Signatures)
    (eqs : List Unify.Equation) :
    ∃ reports, ∃ solved : Occurs.State, ∃ ready : Usable (signature hash layout) ⟨solved.arena, ns, ix, memo⟩,
      ∃ answer finalState,
      Unify.sequence Checked.call ns sigs eqs s = some (reports, solved) ∧
      Unify.Results ns sigs s eqs reports solved ∧
      batch (issue hash layout) ⟨solved.arena, ns, ix, memo⟩ flags = some (answer, finalState) ∧
      BatchResult ready.context flags answer finalState ∧
      (∀ e, (e, .ok ()) ∈ reports → (e.goal finalState.nodes sigs).holds finalState.arena) ∧
      (1 + Occurs.edges finalState.nodes < 2^64 →
        Fresh.Valid finalState.nodes (finalState.resume solved.scratch)) := by
  obtain ⟨reports, solved, run, ok⟩ := Checked.available.sequence_total valid.toInput sigs eqs
  have ready := Usable.from_solver (ix := ix) (provider := signature hash layout)
    (valid.after_many ok) scope size index stamps
  obtain ⟨answer, post, done, change, usable, _, report⟩ := batch_total ready asked
  exact ⟨reports, solved, ready, answer, post, run, ok, done, report,
    fun e h => change.keeps (ok.solved e h), change.resume (valid.after_many ok) usable⟩

end Blood.Compiler.Infer.Tests.Finalize
