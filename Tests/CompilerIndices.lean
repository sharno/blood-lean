import Blood.Compiler.Indices
import Tests.Fixtures

namespace Blood.Compiler.Tests.Indices
open Fixtures

private def element (t : Nat) : Place := ⟨.local 0, [.index t]⟩

example : ¬ Separate (element 0) (element 1) := by decide
example : ¬ Separate (slot 0) (element 1) := by decide
example : Separate ⟨.local 0, [.index 0, .field 0]⟩
    ⟨.local 0, [.index 1, .field 1]⟩ := by decide
example : Step.evaluate (fun _ => 7) (.index 0) =
    Step.evaluate (fun _ => 7) (.index 1) := by decide

private def row : Path := [⟨"rows"⟩]
private def args : Arguments := fun _ => row
example : sliceWrite.claims args .change = [row] := by decide
example : avoids (row ++ [⟨"[42]"⟩]) (sliceWrite.claims args .change) = false := by decide

-- The same instruction may write a different location every time it runs.
example (values : Compiler.Indices) :
    ∃ path ∈ sliceWrite.claims args .change,
      path <+: row ++ [Step.denote values (.index 1)] := by
  exact ⟨row, by decide, List.prefix_append ..⟩

-- The runtime still needs the index operand even when the summary does not.
private def uninitialized : Body := { sliceRead with
  blocks := [⟨[.read 1 ⟨element 0, .value, .copy⟩], .ret 1⟩] }
example : uninitialized.typed = true := by decide
example : (verify uninitialized 20).isSome = false := by decide

private def takeFromIndex : Body := { sliceRead with
  binders := [.mut, .view]
  changes := [[⟨0, [.element]⟩], []]
  blocks := [⟨[.read 0 ⟨slot 1, .value, .copy⟩,
    .read 1 ⟨element 0, .move, .take⟩], .ret 1⟩] }
example : takeFromIndex.checkEffects = true := by decide
example : takeFromIndex.typed = false := by decide

-- An element holding a view forwards its own lender. Describing the
-- container's storage or the root handle would name a different source.
example : sliceLoan.origins = [[⟨[], .view, [.held 0 [.element]]⟩]] := by decide
example : (verify { sliceLoan with origins := [[⟨[], .view, [.held 0 []]⟩]] } 20).isSome =
    false := by decide
example : (verify { sliceLoan with origins := [[⟨[], .view, [.storage 0 [.element]]⟩]] } 20).isSome =
    false := by decide

-- Two shared scalar reads can name the same element. Their payload comes
-- from the actual address. Neither access owns or mutates the element.
private def twoRegisters : Body := { sliceRead with
  temps := [1, 1, 1]
  blocks := [⟨[.read 0 ⟨slot 1, .value, .copy⟩, .read 1 ⟨slot 1, .value, .copy⟩,
    .read 2 ⟨element 0, .value, .copy⟩, .read 2 ⟨element 1, .value, .copy⟩], .ret 2⟩] }

example : twoRegisters.typed = true := by decide
example : twoRegisters.layoutOK = true := by decide
example : (verify twoRegisters 20).isSome = true := by decide
example : { twoRegisters with binders := [.mut, .view] }.layoutOK = false := by decide
example : ¬ twoRegisters.Compatible (element 0) (element 0) := by decide
example : ¬ sliceLoan.Compatible (element 0) (element 1) := by decide

end Blood.Compiler.Tests.Indices
