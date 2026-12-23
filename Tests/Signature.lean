import Blood.Compiler.Signature.Merge
import Tests.Fixtures

namespace Blood.Compiler.Signature.Tests
open Fixtures

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

/-- Include inner literals as independent checked graphs. -/
def allBodies (p : Procedure) := p.outer.body :: p.literals.map Literal.body

/-- The complete graph corpus used in the ownership path replay. -/
def graphs : List Body :=
  bodies ++ regions ++ linked.map Decl.body ++ callbacks.flatMap allBodies ++
    readers.flatMap allBodies ++ cleanups.map (·.decl.body) ++ scopes.flatMap (allBodies ·.proc)

/-- Check each argument's effect row separately and preserve formal
argument order. -/
def stable (b : Body) (k : Effect) :=
  (b.table k).all fun row => decide ((Compact.normalize (mode k) row).kept = row)

/-- Test every result slot on every exit including error rows. -/
def consistent (b : Body) :=
  b.origins.flatten.all fun row => decide ((Origins.collect row.sources).clean.emit = row.sources)

theorem counts : graphs.length = 129 ∧
    (graphs.map (fun b => b.reads.flatten.length)).sum = 193 ∧
    (graphs.map (fun b => b.changes.flatten.length)).sum = 16 ∧
    (graphs.map (fun b => b.origins.flatten.length)).sum = 50 ∧
    (graphs.map (fun b => (b.origins.flatten.flatMap ResultOrigin.sources).length)).sum = 72 := by
  decide +kernel

theorem reproduced : graphs.all (fun b => stable b .read && stable b .change && consistent b)
    = true := by decide +kernel

theorem summaries {b : Body} (mem : b ∈ graphs) (k : Effect) :
    (∀ row ∈ b.table k, Canonical (mode k) row) ∧
    ∀ result ∈ b.origins.flatten,
      (Origins.collect result.sources).clean.emit = result.sources := by
  have ok := List.all_eq_true.mp reproduced b mem
  simp only [Bool.and_eq_true, stable, consistent, List.all_eq_true, decide_eq_true_iff] at ok
  refine ⟨?_, ok.2⟩
  intro row entry
  have eq : (Compact.normalize (mode k) row).kept = row := by
    cases k with
    | read => exact ok.1.1 row entry
    | change => exact ok.1.2 row entry
  exact eq ▸ (Compact.normalize_ok (mode k) row).canonical

private def root : ParamPath := ⟨0, []⟩
private def field : ParamPath := ⟨0, [.field 1]⟩
private def inner : ParamPath := ⟨0, [.field 1, .element]⟩
private def deep : ParamPath := ⟨0, [.field 1, .element, .deref, .field 0]⟩
private def second : ParamPath := ⟨1, []⟩
private def unsorted := [second, field, deep, root, inner, field, second]

example : (Compact.normalize .plain unsorted).kept = [root, second] := by decide +kernel
example : (Compact.normalize .through unsorted).kept = [root, inner, deep, second] := by
  decide +kernel
example : (Compact.normalize .plain unsorted).moved = [field, field, inner, deep] := by
  decide +kernel

-- A covering storage entry keeps the inner loan visible even when
-- it arrives in a separate batch. Both partitions matter on getToken.
example : ((Origins.mk [inner, field] []).clean.add ⟨[root], []⟩).clean =
    ⟨[root], [field, inner]⟩ := by decide +kernel
example : (Origins.mk [root, field] []).clean.emit = [.storage 0 [], .held 0 [.field 1]] := by
  decide +kernel
example : getToken.origins = [[⟨[], .view, (Origins.mk [root, field] []).clean.emit⟩]] := by
  decide +kernel

example : consistent {getToken with origins :=
    [[⟨[], .view, [.storage 0 [], .storage 0 [.field 1]]⟩]]} = false := by decide +kernel

end Blood.Compiler.Signature.Tests
