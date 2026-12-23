import Tests.Numbers.Proof

namespace Blood.Compiler.Own.Numbers.Tests
open Vacancies (ValueId)

/-- Two reads of one stable parameter into distinct index registers. -/
private def control (mutations : List Nat) (ops : List Op) : Context :=
  ⟨⟨[.integer ⟨false, 64⟩, .other], 2, [0, 1], [0, 0], mutations, [], ops, [some ⟨0⟩, some ⟨1⟩]⟩,
   [⟨⟨.local 0, []⟩, 0⟩, ⟨⟨.local 1, [.index 0]⟩, 1⟩,
    ⟨⟨.local 1, [.index 1]⟩, 1⟩]⟩

private def shared : List ValueId := [⟨0⟩, ⟨0⟩]
private def reads : List Op := [.read 0 0, .read 1 0]

example : (control [] reads).validated shared = true ∧
    (control [] reads).replay shared 0 = some 0 := by decide +kernel

/-- Mutable aliases exclude an otherwise identical read. -/
example : (control [0] reads).validated shared = false ∧
    (control [0] reads).replay shared 1 = none := by decide +kernel

/-- A second assignment cannot be justified by the first writer's formula. -/
example : (control [] (reads ++ [.literal 1 0])).validated shared = false := by decide +kernel

/-- A coincidental equality at argument zero cannot certify all inputs. -/
example : (control [] [.read 0 0, .literal 1 0]).validated shared = false := by decide +kernel

example : (control [] [.read 0 0, .unknown 1]).validated shared = false := by decide +kernel

example : (control [] reads).validated [⟨0⟩] = false := by decide +kernel

/-- Copying two literal constants of the same type does share an identity. -/
example : (control [] [.literal 0 11, .literal 1 11]).replay [⟨2⟩, ⟨2⟩] 0 = some 0 := by
  decide +kernel

private def twoTypes : Context :=
  ⟨⟨[.integer ⟨false, 64⟩, .integer ⟨true, 64⟩], 0, [], [0, 1], [], [],
     [.literal 0 11, .literal 1 11], []⟩, []⟩

/-- Equal bits with different type ids are kept distinct. -/
example : twoTypes.replay [⟨0⟩, ⟨1⟩] 0 = some 0 ∧
    twoTypes.replay [⟨0⟩, ⟨0⟩] 1 = none := by decide +kernel

/-- The same-width signed round-trip in the real graph has distinct
value names despite preserving every possible original u64. -/
example : Vacancies.Fixtures.sign.names[0]? ≠ Vacancies.Fixtures.sign.names[9]? ∧
    Vacancies.Fixtures.widen.names[1]? = Vacancies.Fixtures.widen.names[8]? := by decide +kernel

end Blood.Compiler.Own.Numbers.Tests
