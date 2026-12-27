import Tests.Infer.Intern.Fixtures
import Tests.Infer.Intern.Borrow

namespace Blood.Compiler.Infer.Tests.Intern
open Blood.Compiler.Infer.Intern
open Blood.Compiler.Infer.Intern.Fixtures

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Compare every constructor's hash, including binder order, forwarded
nominal paths, closure failures and maximal 32-bit ordinals. -/
theorem hash_words : constructors.nodes.length = 19 ∧
    constructors.nodes.map Structural.hash = constructors.hashes := by decide +kernel

/-- Each tested call receives the actual preceding output cache. -/
theorem observed : calls.length = 8 ∧ Sample.replay [] empty calls = true := by decide +kernel

/-- Both physical agreement with the parsed source and first-use
correctness for every entry in a list of observations. -/
inductive Trace : Storage → List Sample → Prop where
  /-- No calls remain. -/
  | nil (ix : Storage) : Trace ix []
  /-- Observe all outputs and pass the new cache to the next call. -/
  | cons {ix : Storage} {x : Sample} {xs : List Sample}
      (ran : call Structural.hash x.nodes ix (.infer x.query) = some x.result)
      (valid : Correct Structural.hash x.nodes (.infer x.query) x.result)
      (rest : Trace x.cache xs) : Trace ix (x :: xs)

theorem of_replay {ix : Storage} {ns : List Ty} {xs : List Sample}
    (ok : Attached Structural.hash ns ix) (ran : Sample.replay ns ix xs = true) : Trace ix xs := by
  induction xs generalizing ns ix with
  | nil => exact .nil ix
  | cons x xs ih =>
    simp only [Sample.replay, Bool.and_eq_true, decide_eq_true_eq, Sample.agrees_iff] at ran
    obtain ⟨⟨⟨edit, space⟩, observed⟩, rest⟩ := ran
    have valid : Attached Structural.hash x.nodes ix := by
      rcases edit with ⟨⟨more, eq⟩, small⟩ | shorter
      · rw [← eq]
        exact carry ok small
      · exact .shrunk shorter
    obtain ⟨out, model, contract⟩ := borrow_correct space valid (.infer x.query)
    rw [observed] at model
    cases model
    exact .cons ((call_eq space valid).trans observed) contract (ih contract.ready rest)

theorem native : Trace empty calls := of_replay (.empty []) observed.2

end Blood.Compiler.Infer.Tests.Intern
