import Tests.Vacancies.Identity

namespace Blood.Compiler.Own.Vacancies.Tests.Examples

private def g : List Binding :=
  [⟨⟨.local 0, [.index 1, .field 3, .index 2]⟩, 0⟩,
   ⟨⟨.local 0, [.index 2, .field 3, .index 1]⟩, 0⟩,
   ⟨⟨.local 0, [.index 3, .field 3, .index 0]⟩, 0⟩]
private def d : List Id := [⟨4⟩]
private def m : List ValueId := [⟨9⟩, ⟨8⟩, ⟨9⟩, ⟨8⟩]
private def x : Slot := ⟨⟨4⟩, [⟨8⟩, ⟨9⟩]⟩
private def y : Slot := ⟨⟨4⟩, [⟨9⟩, ⟨8⟩]⟩
private def first : Key := ⟨x, ⟨11⟩, ⟨1⟩⟩
private def second : Key := ⟨x, ⟨12⟩, ⟨2⟩⟩
private def other : Key := ⟨y, ⟨13⟩, ⟨3⟩⟩

private theorem fits : ∀ b ∈ g, b.place.steps.length < 2^64 := by
  simp [g]

example : analyze g d m 2 [.remove first] [[.remove second], [.remove first]] =
    some (true, []) := by
  rw [analyze_exact (s := x) fits (by decide +kernel) _ _ (by decide +kernel)]
  decide +kernel

example : analyze g d m 0 [] [[.remove first], [.remove second]] =
    some (false, []) := by
  rw [analyze_exact (s := x) fits (by decide +kernel) _ _ (by decide +kernel)]
  decide +kernel

example : analyze g d m 0 [.remove first] [[.remove first, .store x]] =
    some (false, []) := by
  rw [analyze_exact (s := x) fits (by decide +kernel) _ _ (by decide +kernel)]
  decide +kernel

example : analyze g d m 1 [.remove first] [[.remove other]] =
    some (false, [⟨first, true⟩]) := by
  rw [analyze_exact (s := y) fits (by decide +kernel) _ _ (by decide +kernel)]
  decide +kernel

example : fill g d [⟨9⟩] 0 [⟨first, false⟩] = none := by
  rw [fill_missing fits (by decide +kernel)]
  rfl

example : fill g [] [] 3 [] = some (false, []) := by
  rw [fill_missing fits (by decide +kernel)]
  rfl

example : updateBlock [[⟨other, false⟩], [⟨first, false⟩]] 1
    [⟨second, false⟩, ⟨second, false⟩] false =
    some (true, [[⟨other, false⟩], [⟨first, false⟩, ⟨second, false⟩]]) := by
  exact (reached [[⟨other, false⟩]] [] [⟨first, false⟩] [⟨second, false⟩, ⟨second, false⟩]
    (by decide +kernel)).trans (by decide +kernel)

end Blood.Compiler.Own.Vacancies.Tests.Examples
