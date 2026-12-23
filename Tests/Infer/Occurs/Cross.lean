import Tests.Infer.Fixtures
import Tests.Infer.Occurs.Linked

namespace Blood.Compiler.Infer.Tests
open Fixtures (searches)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem checked_searches : searches.all Occurs.Sample.agrees = true := by decide +kernel

/-- Replay the parsed source and interpret every answer as a proposition
about finite paths in the independent graph specification. -/
theorem search_exact (s : Occurs.Sample) (checked : s.agrees = true) :
    occurs s.before s.nodes s.variableId s.target = some (s.result, s.after) ∧
    (s.result = true ↔ Mentions s.nodes s.before.arena (s.before.arena.lookup s.variableId).1 s.target) ∧
    s.after.scratch.Valid := by
  simp only [Occurs.Sample.agrees, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    checks_iff] at checked
  obtain ⟨⟨⟨⟨⟨valid, hops⟩, queue⟩, ok⟩, inside⟩, run⟩ := checked
  have exactRun := (occurs_eq valid ⟨hops, queue⟩ ok inside s.target).trans run
  obtain ⟨out, after, ran, path, _, _, reusable, _⟩ :=
    occurs_correct valid ⟨hops, queue⟩ ok inside s.target
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ran.symm.trans exactRun))
  exact ⟨exactRun, path, reusable⟩

theorem native_search {s : Occurs.Sample} (member : s ∈ searches) :
    occurs s.before s.nodes s.variableId s.target = some (s.result, s.after) ∧
    (s.result = true ↔ Mentions s.nodes s.before.arena (s.before.arena.lookup s.variableId).1 s.target) :=
  let h := search_exact s (List.all_eq_true.mp checked_searches s member)
  ⟨h.1, h.2.1⟩

theorem search_coverage : searches.length = 14 ∧ (searches.filter (·.result)).length = 7 ∧
    Fixtures.sharedHit.after = Fixtures.sharedMiss.before ∧
    Fixtures.sharedMiss.after.scratch.work.length = 11 ∧
    Fixtures.wrapped.after.scratch.gen = 1 ∧ Fixtures.wrapped.after.scratch.seen.getLast? = some 0 ∧
    Fixtures.nestedHit.before.arena = Fixtures.nestedHit.after.arena ∧
    Fixtures.compressionHit.before.arena ≠ Fixtures.compressionHit.after.arena := by decide +kernel

/-- Any corruption of the queue, an answer or the variable table is visible. -/
example : ({ Fixtures.cyclicMiss with after.scratch.work := [] }).agrees = false ∧
    ({ Fixtures.cyclicHit with result := false }).agrees = false ∧
    ({ Fixtures.direct with before.arena.tys := [] }).agrees = false ∧
    ({ Fixtures.leaf with variableId := ⟨2⟩ }).agrees = false ∧
    ({ Fixtures.wrapped with after.scratch.gen := 0 }).agrees = false := by decide +kernel

end Blood.Compiler.Infer.Tests
