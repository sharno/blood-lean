import Blood.Compiler.Ownership.Check
import Tests.Ownership.Fixtures
import Tests.Fixtures

namespace Blood.Compiler.Ownership.Tests
open Blood.Compiler.Ownership.Fixtures

/-- One unconditional defer on the first input. -/
def one : Duties := .scheduled { deferred := [.always 0] }
/-- Two unconditional defers in argument order. -/
def pair : Duties := .scheduled { deferred := [.always 0, .always 1] }
/-- Clean up both on failure and return the second on success. -/
def deal : Duties := .scheduled { deferred := [.always 0, .onError 1], returned := some 1 }
/-- A direct call on the first input. -/
def immediate : Duties := .scheduled { direct := [slot 0] }

/-- All callers, in definition-table order. -/
def clients : List (ResourceProc × Duties) :=
  [(report, one), (fallible, one), (relay, one), (bundle, one), (choose, pair),
    (drain, one), (swap, one), (deliver, deal), (direct, immediate)]

/-- Run the same certificate builder on every caller. -/
def accepts (p : ResourceProc × Duties) : Bool :=
  (verify (.linked program p.1) p.2 350).isSome

/-- Recheck every existing standalone ownership fixture with the
combined semantics and no cleanup contract. -/
theorem standalone :
    Blood.Compiler.Fixtures.bodies.length = 50 ∧
    Blood.Compiler.Fixtures.bodies.all (fun b => (verify (.plain b) .transfer 350).isSome) = true :=
  by decide +kernel

/-- Both branches, both structured exits, and arbitrary loop visits
are covered by the certificates computed here. -/
theorem combined :
    program = finish :: clients.map Prod.fst ∧ Cleanup.consumer finish = true ∧
    clients.length = 9 ∧ clients.all accepts = true := by decide +kernel

open Blood.Compiler.Fixtures (cleanup both early guarded handoff mixed cleanups)

/-- Replay the older standalone cleanup fixtures in the combined checker. -/
theorem previous :
    let onError := Duties.scheduled {deferred := [.onError 0], returned := some 0}
    let old : List (ResourceProc × Duties) :=
      [(cleanup, one), (both, pair), (early, one), (guarded, pair), (handoff, onError),
        (mixed, deal), (Blood.Compiler.Fixtures.immediate, immediate)]
    old.map Prod.fst = cleanups.tail ∧
      old.all (fun p => (verify (.linked cleanups p.1) p.2 350).isSome) = true := by decide +kernel

end Blood.Compiler.Ownership.Tests
