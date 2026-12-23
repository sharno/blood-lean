import Tests.Vacancies.Cross
import Blood.Compiler.Own.Numbers.Mode

namespace Blood.Compiler.Own.Numbers.Tests
open Vacancies (Snapshot)
open Vacancies.Fixtures

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

/-- The operation columns are paired by probe, in the same run. -/
def batches : List (Snapshot × Input) := graphs.zip inputs

/-- Keep the generated names aligned with the checked flow cases. -/
theorem order : inputs = [swapInputs, straightInputs, bothInputs, thenOnlyInputs, elseOnlyInputs,
    splitSlotsInputs, fixedBothInputs, overLoopInputs, refillLoopInputs, takeLoopInputs,
    narrowInputs, signInputs, widenInputs] := rfl

theorem all_matched : batches.map Prod.fst = graphs ∧ batches.map Prod.snd = inputs := by
  exact ⟨rfl, rfl⟩

/-- Recover the mode inputs and original CFG addresses. -/
def context (t : Snapshot) (p : Input) : Context := ⟨p, t.paths.bindings⟩

theorem replays : batches.all (fun (t, p) => ((context t p).replay t.names 1).isSome) = true := by
  decide +kernel

/-- The first pass reads a return local before its forward copy is processed. -/
theorem rounds : batches.map (fun (t, p) => (context t p).replay t.names 1) =
    some 1 :: List.replicate 12 (some 0) := by decide +kernel

theorem mode_columns {t : Snapshot} {p : Input} (h : (t, p) ∈ batches) (extra : Nat) :
    (context t p).solve (extra + 1) = some ⟨p.observed, t.names⟩ := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp replays _ h)
  have bound := ((context t p).settled_sound ((context t p).replay_sound hn)).1
  exact (context t p).solve_exact hn (by omega)

end Blood.Compiler.Own.Numbers.Tests
