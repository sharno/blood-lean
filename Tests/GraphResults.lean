import Blood.Scalar.Scan
import Tests.SourceText
import Tests.Fixtures

namespace Blood.Scalar.Sample
open Blood.Compiler

-- Normalization explores both arms, including the longer untaken one.
example : Recover.check maximum Fixtures.maximum 3 = false := by decide
example : Recover.check maximum Fixtures.maximum 4 = true := by decide

-- The same mathematical expression has different boundary behavior
-- depending on whether overflow is a trap or a wrapped value.
example : Recover.check wrapped Fixtures.checkedAdd 4 = false := by decide
example : Recover.check checkedAdd Fixtures.wrapped 4 = false := by decide
example : Recover.check shifted Fixtures.quotient 4 = false := by decide

-- A graph returning its first argument after dividing by zero cannot be
-- certified against the identity expression, even though its returned
-- register is the right one whenever a return happens.
private def identityWord : Definition := ⟨"identityWord", .binary, .checked, .var .left⟩

private def discarded : Body :=
  { Fixtures.quotient with blocks := Fixtures.quotient.blocks.map fun b => { b with term := .ret 0 } }

example : (verify discarded 12).isSome = true := by decide
example : Recover.check identityWord discarded 4 = false := by decide
example : graph discarded (pair 9 3) = some (.value 9) := by decide
example : graph discarded (pair 9 0) = some .division := by decide

end Blood.Scalar.Sample
