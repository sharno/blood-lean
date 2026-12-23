import Blood.Compiler.Link
import Tests.Fixtures

namespace Blood.Compiler.Tests.Link
open Fixtures

private def direct (c d : Decl) : Bool := c.forward.any (Forward.links c d)

example : linked.length = 21 := by decide
example : linked.all (fun d => d.body.checkEffects) = true := by decide
example : direct relay leafB = true := by decide
example : direct relayAgain relay = true := by decide
example : direct nestedField leafB = true := by decide
example : direct pickSwap pickOne = true := by decide
example : direct relayHeld leafHeld = true := by decide
example : direct relayChoice leafChoice = true := by decide
example : direct readVia readField = true := by decide
example : direct writeVia writeField = true := by decide
example : direct writeNested writeField = true := by decide
example : direct incrementVia increment = true := by decide

-- The underlying Pair is slot 2 in the outer function and slot 0 in leafB.
example : nestedField.typeAt ⟨.local 0, [.field 0]⟩ = some (.nominal 14) := by decide
example : leafB.typeAt (slot 0) = some (.nominal 14) := by decide

-- Local type ordinals alone cannot distinguish two unrelated definitions.
example : direct nestedField { leafB with slots := [15] } = false := by decide
example : direct relay { leafB with row := 15 } = false := by decide
example : direct relay { leafB with body := { leafB.body with reads := [[]] } } = false := by decide
example : direct writeVia { writeField with body := { writeField.body with binders := [.view] } }
    = false := by decide
example : direct writeNested readField = false := by decide

-- No caller can pass verification as a leaf by suppressing the call.
example : (verify relay.body 30).isSome = false := by decide
example : (verify writeNested.body 30).isSome = false := by decide

private def first : Wire := ⟨0, [0], 0, .exclusive⟩
example : ¬ Compatible first ⟨0, [], 1, .shared⟩ := by decide
example : ¬ Compatible first ⟨0, [0, 1], 1, .exclusive⟩ := by decide
example : Compatible first ⟨0, [1], 1, .exclusive⟩ := by decide

end Blood.Compiler.Tests.Link
