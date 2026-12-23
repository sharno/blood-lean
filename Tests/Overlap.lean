import Tests.PlaceSource
import Blood.Compiler.Overlap.Typed
import Blood.Compiler.Overlap.Projection

namespace Blood.Compiler.Overlap.Tests

private def f0 : Key := .field 0
private def f1 : Key := .field 1

example : compareSteps [f0] [f0] = .equal := by decide
example : compareSteps [] [f0] = .proper := by decide
example : compareSteps [f0] [f1] = .disjoint := by decide
example : compareSteps [.payload 0 1] [.payload 1 1] = .disjoint := by decide
example : compareSteps [.payload 0 1] [.field 1] = .unknown := by decide
example : compareSteps [.unionField 0, f0] [.unionField 1, f1] = .unknown := by decide
example : compareSteps [.unionField 0, f0] [.unionField 0, f1] = .disjoint := by decide
example : compareSteps [.element, f1, f0] [.element, .element, f1, f0] =
    .unknown := by decide
example : compareSteps [.deref, f0] [.element, f1] = .unknown := by decide

-- A disagreement without a common parent type. A naïve prefix check
-- alone would allow these to be owned separately.
private def elem : Place := ⟨.local 0, [.index 0]⟩
private def field : Place := ⟨.local 0, [.field 0]⟩

example : Separate elem field ∧ cfgAlias elem field = true := by decide
example (b : Body) (ok : b.typed = true) {t u : Ty}
    (a : b.typeOf elem = some t) (c : b.typeOf field = some u) : False := by
  have : cfgAlias elem field = false := (cfgAlias_iff ok a c).mpr (by decide)
  contradiction

example : cfgHole (.index ⟨0⟩) ≠ cfgHole (.index ⟨1⟩) := by decide
example : (cfgHole (.index ⟨0⟩)).key = (cfgHole (.index ⟨1⟩)).key := rfl
example : birHole (.index 3 2 .checked) = birHole (.index 3 4 (.indexMax 7)) := rfl
example : birHole (.index 3 2 .proved) ≠ birHole (.index 4 2 .proved) := by decide
example : Hole.decode ⟨.deref, some 1⟩ = none := rfl
example : Hole.decode ⟨.element, none⟩ = none := rfl

-- A non-injective register map need not preserve hole identity.
example : ∃ xs ys ps qs, Lowered (fun _ => 0) xs ps ∧ Lowered (fun _ => 0) ys qs ∧
    xs ≠ ys ∧ ps.map birHole = qs.map birHole :=
  ⟨_, _, _, _, .cons (.index ⟨0⟩ 1 .proved) .nil, .cons (.index ⟨1⟩ 1 .proved) .nil,
    by decide, rfl⟩

end Blood.Compiler.Overlap.Tests
