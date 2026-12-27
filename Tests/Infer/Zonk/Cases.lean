import Blood.Compiler.Infer.Zonk.Compose
import Tests.Infer.Fixtures

namespace Blood.Compiler.Infer.Tests.Finalize
open Zonk
open Intern.Checker (Cache)

private def accept : Layout Nat := fun _ seen _ => (.ok (), seen + 1)
private def refuse : Layout Nat := fun _ seen _ => (.error .malformed, seen + 1)
private def constantHash : Intern.Hash := fun _ => 0

/-- All old keys look live again after a naive wrapping increment. -/
private def stale : Memo :=
  ⟨List.replicate 9 1, List.replicate 9 (.done ⟨42⟩), 0xffffffff⟩

private def input (s : Occurs.State) : State (Cache Nat) :=
  ⟨s.arena, Fixtures.bindUnit.nodes, ⟨Intern.empty, 0⟩, stale⟩

private def before := input Fixtures.bindUnit.before
private def after := input Fixtures.bindUnit.after
private def flags := [false, true, true, true, true, true, true, true]

private def observe {α : Type} : Except Error α → Error ⊕ α
  | .error e => .inl e
  | .ok value => .inr value

private def results (s : State (Cache Nat)) :=
  (batch (issue constantHash accept) s flags).map fun (answer, post) =>
    (observe answer, post.nodes, post.index.rest, post.memo.gen)

/-- Before binding the last free variable, the shared child blocks
all seven requested roots. Epoch wrap clears the false success. -/
theorem unresolved_batch :
    results before = some (.inr (List.replicate 8 none), before.nodes, 0, 1) := by decide +kernel

/-- The source origin follows the representative below two physical
aliases and a tuple with two copies of the same child. -/
theorem first_origin :
    (single (issue constantHash accept) before ⟨5⟩).map (observe ∘ Prod.fst) =
      some (.inl (.unresolved ⟨2⟩ ⟨2, 2⟩)) := by decide +kernel

/-- Only one tuple check, even with a shared subgraph and a constant
hash. Later roots see earlier publications. -/
theorem resolved_batch :
    results after = some (.inr [none, some ⟨8⟩, some ⟨8⟩, some ⟨0⟩, some ⟨8⟩, some ⟨9⟩,
      some ⟨8⟩, some ⟨10⟩], after.nodes ++ [.tuple [0, 0], .slice 8, .buf 8], 1, 1) := by decide +kernel

/-- A signature failure keeps its cache write, and a later batch
cannot mistake abandoned active markers for cycles. -/
theorem retry :
    (batch (issue constantHash refuse) after flags).bind (fun
      | (.error (.unsupported .malformed), post) =>
        if post.index.rest = 1 then results post else none
      | (.error .malformed, _) | (.error (.unresolved ..), _) | (.ok _, _) => none) =
        some (.inr [none, some ⟨8⟩, some ⟨8⟩, some ⟨0⟩, some ⟨8⟩, some ⟨9⟩,
          some ⟨8⟩, some ⟨10⟩], after.nodes ++ [.tuple [0, 0], .slice 8, .buf 8], 2, 2) := by decide +kernel

/-- A previously unknown variable that resolves directly to Unit
uses no memo or layout cache, even with wrap pending. -/
theorem direct :
    (single (issue constantHash refuse) after ⟨3⟩).map (fun (answer, post) =>
      (observe answer, post.memo, post.index.rest)) = some (.inr ⟨0⟩, stale, 0) := by decide +kernel

end Blood.Compiler.Infer.Tests.Finalize
