import Blood.Compiler.Exits
import Tests.Fixtures

namespace Blood.Compiler.Tests.Exits
open Fixtures

private def entryStore (b : Body) : Option (Store Place) := do
  let blk ← b.blocks[b.entry]?
  runBlock blk (b.start id)

-- The transfer from a moved argument changes the callee's local slot.
-- The old value of the mutable argument is the one returned to the caller.
example : passToken.retained = [] := by decide
example : (entryStore passToken).bind (Store.fetch (temp 0)) = some (.owner (slot 0)) := by decide
example : Fixtures.replace.retained = [slot 0] := by decide
example : (entryStore Fixtures.replace).bind (Store.fetch (slot 0)) =
    some (.owner (slot 1)) := by decide
example : (entryStore Fixtures.replace).bind (Store.fetch (temp 3)) =
    some (.owner (slot 0)) := by decide
example : (entryStore Fixtures.replace).bind (Store.fetch (slot 1)) = none := by decide

-- Exercise all paths through an exported branch without selecting a flag.
private def whenProof : Verified replaceWhen := (verify replaceWhen 120).get (by decide)
example {i t : Nat} {s out : Store Place} {blk : Block}
    (ran : Arrives replaceWhen runBlock (replaceWhen.start id) i s)
    (found : replaceWhen.blocks[i]? = some blk) (step : runBlock blk s = some out)
    (ret : blk.term = .ret t) (p : Place) :
    (deliveredIds replaceWhen t out).count p = if p ∈ [slot 0, slot 1] then 1 else 0 :=
  whenProof.once_per_place ran found step (.inl ret) p

private def lost : Body := { passToken with
  temps := [0]
  result := 0
  blocks := [⟨[.pure 0 (.bits 0) [] .checked], .ret 0⟩] }
example : lost.typed = true := by decide
example : (verify lost 10).isSome = false := by decide

-- Moving a resource to a second temporary and leaving it there is also a leak.
private def stale : Body := { lost with
  temps := [0, 1]
  blocks := [⟨[.read 1 ⟨slot 0, .value, .take⟩, .pure 0 (.bits 0) [] .checked], .ret 0⟩] }
example : stale.typed = true := by decide
example : (verify stale 10).isSome = false := by decide

-- A moved argument cannot lend its storage to a result, even if the
-- manufactured origin list says it does.
example : passToken.survives passToken.input (.storage (slot 0)) = false := by decide

-- Arms one and two are distinct. Reordering the table changes their types.
example : chooseError.errors = [[0], [1]] := by decide
example : { chooseError with errors := [[1], [0]] }.typed = false := by decide
example : { chooseError with errors := [[0]] }.typed = false := by decide
example : { reject with errors := [] }.typed = false := by decide
example : reject.termOK (.raise 0 0) = false := by decide
example : reject.termOK (.raise 2 0) = false := by decide
example : (entryStore reject).bind (Store.fetch (temp 0)) = some (.owner (slot 0)) := by decide

-- Borrowed slots have to be full even on the failure path.
private def missing : Body := { abortSwap with
  blocks := [⟨[.read 0 ⟨⟨.local 0, [.field 0]⟩, .move, .take⟩, .make 6 (.record 4 []) []],
    .raise 1 6⟩] }
example : missing.typed = true := by decide
example : (verify missing 12).isSome = false := by decide

private def swapped : Verified abortSwap := (verify abortSwap 120).get (by decide)
example {i t r : Nat} {s out : Store Place} {blk : Block}
    (ran : Arrives abortSwap runBlock (abortSwap.start id) i s)
    (found : abortSwap.blocks[i]? = some blk) (step : runBlock blk s = some out)
    (raised : blk.term = .raise r t) :
    abortSwap.restored out = true ∧ (deliveredIds abortSwap t out).Perm (inventory (abortSwap.start id)) :=
  (swapped.failure ran found step raised).2.2

end Blood.Compiler.Tests.Exits
