import Blood.Compiler.Ownership.Replay
import Tests.Ownership.Examples

namespace Blood.Compiler.Ownership.Tests
open Blood.Compiler.Ownership.Fixtures
open Cleanup (State)

private structure Observation where
  term : Term
  order : List Cleanup.Event
  masks : List Nat
  payload : Cell Place
deriving DecidableEq

/-- A direct path observation. No verifier, postcondition, summary
or schedule participates in this evaluator. -/
private def observe (d : ResourceProc) (route : List Nat) (reg : Nat) :
    Option Observation := do
  let x := Subject.linked program d
  let (term, out) ← replay x x.body.entry (beginState x) route
  let value ← Store.fetch (temp reg) out.store
  return ⟨term, out.history.reverse, out.masks, value⟩

private def first : Place := ⟨.local 1, [.field 0]⟩
private def second : Place := ⟨.local 1, [.field 1]⟩
private def masked (i : Nat) : Cleanup.Event := ⟨slot i, .masked⟩

theorem both_exits :
    observe fallible [3, 1, 6, 7, 11, 12, 8] 13 =
      some ⟨.ret 13, [masked 0], [], .loan (.storage first)⟩ ∧
    observe fallible [2, 4, 9, 10, 5] 6 =
      some ⟨.raise 1 6, [masked 0], [], .package (.record 7 []) []⟩ ∧
    observe deliver [3, 1, 8, 9, 15, 16, 10] 12 =
      some ⟨.ret 12, [masked 0], [], .owner (slot 1)⟩ ∧
    observe deliver [2, 4, 11, 12, 5, 6, 13, 14, 7] 9 =
      some ⟨.raise 1 9, [masked 1, masked 0], [], .package (.record 5 []) []⟩ := by
  decide +kernel

theorem packages :
    observe bundle [1, 3, 4, 2] 5 =
      some ⟨.ret 5, [masked 0], [], .package (.record 4 [3, 3]) [.held (slot 2), .held (slot 1)]⟩ ∧
    observe relay [1, 3, 4, 2] 3 =
      some ⟨.ret 3, [masked 0], [], .loan (.held (slot 1))⟩ := by decide +kernel

-- Evaluate zero and two iterations as witnesses, then prove the
-- same frame theorem for every iteration count and every instruction.
example :
    observe drain [1, 4, 2, 5, 6, 8, 9, 7] 16 =
      some ⟨.ret 16, [masked 0], [], .loan (.storage first)⟩ ∧
    observe drain [1, 3, 1, 3, 1, 4, 2, 5, 6, 8, 9, 7] 16 =
      some ⟨.ret 16, [masked 0], [], .loan (.storage first)⟩ := by decide +kernel

private def loop : Subject := .linked program drain
private def checked : Verified loop one := (verify loop one 350).get (by decide +kernel)

theorem every_iteration {trace : List Op} {pc i : Nat} {s : State}
    (ran : Reached loop trace pc i s) :
    Sound loop one trace pc i s ∧ s.store.lookup first = some (.owner first) := by
  have sound := checked.sound ran
  refine ⟨sound, ?_⟩
  have frame := sound.frame (p := first) (j := 1) (fun _ => []) (fun _ => 0)
    (by decide +kernel) rfl (by decide +kernel)
  rw [frame]
  decide +kernel

-- Immediately after the first move the owner is in transit and the
-- original slot is not available. At return both fields are refilled.
private def positions (s : State) :=
  (s.store.lookup first, s.store.lookup second, s.store.lookup (temp 3))

theorem swap_places :
    let x := Subject.linked program swap
    let entry := x.body.blocks[0]?
    (entry.bind fun block =>
      ((block.ops.take 1).foldlM (advance x) (beginState x)).map positions) =
      some (some .hole, some (.owner second), some (.owner first)) ∧
    ((replay x 0 (beginState x) [1, 3, 4, 2]).map (positions ·.2)) =
      some (some (.owner second), some (.owner first), some .hole) ∧
    observe swap [1, 3, 4, 2] 12 =
      some ⟨.ret 12, [masked 0], [], .loan (.storage first)⟩ := by decide +kernel

end Blood.Compiler.Ownership.Tests
