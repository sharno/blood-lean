import Blood.Compiler.Infer.Unify.Nominal.Compare
import Tests.Infer.Unify.Signatures

namespace Blood.Compiler.Infer.Tests
open Prove.Source.Typed (Function)

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- Lines 405–412 of compiler/check/types/infer.blood. -/
def nominalText := include_str "../../../bridge/upstream/infer_same_nominal.blood"

theorem nominal_source : Surface.parse nominalText = some Unify.Nominal.comparePaths.erase := by
  decide +kernel

/-- The checked comparison can use any interpretation of the nonempty paths. -/
def sameNominal (sigs : Unify.Signatures) (p q : Types.Path) : Option Bool :=
  Unify.Nominal.comparePaths.checked nominalText Unify.Source.meaning (sigs, p, q, ())

theorem sameNominal_eq (sigs : Unify.Signatures) (p q : Types.Path) :
    sameNominal sigs p q = some (Unify.sameNominal sigs p q) := by
  have parsed : Unify.Nominal.comparePaths.reader nominalText = some Unify.Nominal.comparePaths.erase :=
    nominal_source
  rw [sameNominal, Function.checked_eq parsed, Unify.Nominal.compare_eq]

namespace Signatures

/-- Eliminate only the interpreter failure that the source proof ruled
out. A genuine negative answer remains an absent signature. -/
def checked (s : Unify.Nominal.Table) : Unify.Signatures := fun p =>
  (row s p).get (by rw [row_eq]; rfl)

theorem checked_eq (s : Unify.Nominal.Table) : checked s = s.lookup := by
  funext p
  simp [checked, row_eq]

/-- The five linked source declarations compare exactly resolved names,
including the separate summand for unresolved spellings. -/
theorem same_iff (s : Unify.Nominal.Table) (p q : Types.Path) :
    sameNominal (checked s) p q = some true ↔ Unify.name s.lookup p = Unify.name s.lookup q := by
  rw [checked_eq, sameNominal_eq, Option.some.injEq, Unify.sameNominal_iff]

private def aliases : Unify.Nominal.Table := ⟨2, 0, [0, 1], [[some 1], []], []⟩

/-- Distinct direct spellings may agree, two different misses cannot
alias, and an identical forwarded spelling still agrees with itself. -/
example :
    sameNominal (checked aliases) ⟨[0, 0], false⟩ ⟨[1], false⟩ = some true ∧
    sameNominal (checked aliases) ⟨[2], false⟩ ⟨[3], false⟩ = some false ∧
    sameNominal (checked aliases) ⟨[0], true⟩ ⟨[0], true⟩ = some true ∧
    sameNominal (checked aliases) ⟨[0], true⟩ ⟨[0], false⟩ = some false := by
  simp only [checked_eq, sameNominal_eq]
  decide +kernel

end Signatures
end Blood.Compiler.Infer.Tests
