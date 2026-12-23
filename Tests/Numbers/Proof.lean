import Tests.Numbers.Replay
import Tests.Numbers.Casts
import Blood.Compiler.Own.Numbers.Continuity

namespace Blood.Compiler.Own.Numbers.Tests
open Vacancies (Snapshot Instruction Answer OpId)
open Dataflow (Before)
open Types (Format)

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- Check every index occurrence against the definitions that can change
its value, independently of the identity table replay. -/
theorem origins : batches.all (fun (t, p) => (context t p).validated t.names) = true := by
  decide +kernel

/-- No accepting case relies on treating two unequal ids as disjoint. -/
theorem continuity : Vacancies.Fixtures.graphs.all (fun t =>
    t.decode.any (fun c => uninterrupted c.graph)) = true := by decide +kernel

variable {t : Snapshot} {p : Input} {c : Dataflow.Certificate Instruction (List Vacancies.Row)}
  {v : Vacancies.Site} {op : OpId} {a : Answer} {trace : List Instruction}

theorem verified (pair : (t, p) ∈ batches) (decoded : t.decode = some c) :
    t.Exact c ∧ (context t p).validated t.names = true ∧ uninterrupted c.graph = true := by
  have member : t ∈ Vacancies.Fixtures.graphs := by
    rw [← all_matched.1]
    exact List.mem_map_of_mem (f := Prod.fst) pair
  obtain ⟨other, ok⟩ := Vacancies.Tests.checked member
  obtain rfl := Option.some.inj (ok.decoded.symm.trans decoded)
  have trusted := List.all_eq_true.mp continuity t member
  exact ⟨ok, List.all_eq_true.mp origins _ pair, by simpa [ok.decoded] using trusted⟩

/-- Every indexed linear IntoEmpty in the batch has a specific matching take
on each path. Concrete indices can be read in different states. The proof
assumes only that both reads are defined and execute the projected writes
with the same function parameters. -/
theorem matching_take (pair : (t, p) ∈ batches) (decoded : t.decode = some c)
    (path : Before c.graph trace (.store v op a)) (filled : a.action = .intoEmpty) :
    ∃ pre u loan id post, trace = pre ++ .remove u loan id :: post ∧
      (∀ i ∈ post, notStore i) ∧ ∀ {args x y l r},
        Access (context t p) args u.place x l →
        Access (context t p) args v.place y r →
        x.root = y.root ∧ x.steps.map (Step.denote l) = y.steps.map (Step.denote r) := by
  obtain ⟨flow, valid, noStore⟩ := verified pair decoded
  exact uninterrupted_refill (input := p) (cert := (context t p).infer t.names)
    flow.toChecked valid noStore path filled

/-- One narrowing round-trip changes the integer. -/
example : (Format.mk false 64).cast ((Format.mk false 8).cast 256) = 0 := by decide +kernel

/-- A signed round-trip can be an identity even when each individual
conversion is ineligible for forwarding. -/
theorem roundtrip (x : Int) (fits : (Format.mk false 64).holds x) :
    (Format.mk false 64).cast ((Format.mk true 64).cast x) = x :=
  Format.round_trip (by decide) rfl fits

end Blood.Compiler.Own.Numbers.Tests
