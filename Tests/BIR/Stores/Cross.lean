import Tests.BIR.Stores.Fixtures
import Tests.BIR.Stores.Linked
import Tests.Numbers.Proof
import Blood.Compiler.BIR.Stores.Alignment

namespace Blood.Compiler.BIR.Stores.Tests
open Own
open Own.Vacancies (Instruction)
open Dataflow (Before)
open Fixtures

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- Shared source programs, with independent captures of flow and BIR. -/
def samples : List Sample :=
  [⟨Vacancies.Fixtures.swap, Vacancies.Fixtures.swapInputs, swap⟩,
   ⟨Vacancies.Fixtures.straight, Vacancies.Fixtures.straightInputs, straight⟩,
   ⟨Vacancies.Fixtures.both, Vacancies.Fixtures.bothInputs, both⟩,
   ⟨Vacancies.Fixtures.fixedBoth, Vacancies.Fixtures.fixedBothInputs, fixedBoth⟩,
   ⟨Vacancies.Fixtures.overLoop, Vacancies.Fixtures.overLoopInputs, overLoop⟩,
   ⟨Vacancies.Fixtures.widen, Vacancies.Fixtures.widenInputs, widen⟩]

theorem coverage : snapshots = samples.map Sample.bir ++ [plain, field] := rfl

theorem inputs {x : Sample} (hx : x ∈ samples) : (x.cfg, x.defs) ∈ Numbers.Tests.batches := by
  simp only [samples, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem alignment : samples.all Sample.check = true := by decide +kernel

theorem replays : snapshots.all (fun a => a.replay == some a.observed) = true := by decide +kernel

/-- Compare the result of the actual guard expression with the outcome
of the entire upstream verifier on every captured function. -/
theorem full_agreement {a : Snapshot} (h : a ∈ snapshots) : replay a = some a.observed := by
  rw [replay_eq]
  exact beq_iff_eq.mp (List.all_eq_true.mp replays a h)

/-- A non-linear element and a direct linear field are independent controls. -/
theorem controls : plain.observed = .passed ∧ field.observed = .passed ∧
    plain.decisions = [⟨10, .intoEmpty, false⟩] ∧ field.decisions = [] := by decide +kernel

/-- The CFG and BIR observations concern one address. Every visit to
the CFG store follows an unrefilled take. The parsed BIR guard rejects
the emitted store even if only its annotation is changed. -/
theorem disagreement {x : Sample} (mem : x ∈ samples) :
    ∃ c v op s, x.cfg.Exact c ∧ Correspond x v op s ∧
      (∃ prior, Before c.graph prior (.store v op accepted)) ∧
      (∀ prior, Before c.graph prior (.store v op accepted) →
        Numbers.Open v.slot prior ∧
        ∃ xs, Vacancies.Tests.fill x.cfg.paths.bindings x.cfg.paths.mapping x.cfg.names v.place xs =
          some (true, (Vacancies.refill xs v.slot).2)) ∧
      (∀ n, store x.bir.slots x.bir.flags { s with note := n } =
        some (.failed (s.fault .fillOccupied))) ∧ replay x.bir = some x.bir.observed := by
  obtain ⟨c, v, op, s, dec, visit, corr⟩ := Sample.sound (List.all_eq_true.mp alignment x mem)
  obtain ⟨exactRows, _, stable⟩ := Numbers.Tests.verified (inputs mem) dec
  obtain ⟨trace, path, _⟩ := exactRows.witness visit
  refine ⟨c, v, op, s, exactRows, corr, ⟨trace, path⟩, ?_, ?_, full_agreement ?_⟩
  · intro prior before
    obtain ⟨xs, _, result, _⟩ := Vacancies.Tests.source_store exactRows.toChecked before
    exact ⟨Numbers.uninterrupted_sound exactRows.toChecked stable before rfl, xs, result⟩
  · intro n
    rw [note_irrelevant, store_eq, corr.guardResult]
  · rw [coverage]
    exact List.mem_append_left _ (List.mem_map_of_mem mem)

/-- A concrete instruction, including its checked bounds and source register. -/
theorem swap_site : swap.observed = .failed ⟨1, 2, .fillOccupied⟩ ∧
    swap.stores.filter (fun s => s.place.steps.any isIndex) =
      [⟨1, 2, ⟨0, [.index 5 1 .checked]⟩, 6, .plain⟩] := by decide +kernel

end Blood.Compiler.BIR.Stores.Tests
