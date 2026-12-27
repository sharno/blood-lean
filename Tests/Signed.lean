import Blood.Prove.Signed.Multiply
import Blood.Prove.Signed.Divide
import Blood.Prove.Witness.Offsets

namespace Blood.Prove.Signed.Tests
open Witness

example : checkedAdd Int64.maxValue 1 = none := by decide
example : checkedSub Int64.minValue 1 = none := by decide
example : checkedSub 0 Int64.minValue = none := by decide
example : checkedMul 0 Int64.minValue = some 0 := by decide
example : checkedMul (-1) Int64.minValue = none := by decide
example : checkedMul Int64.minValue (-1) = none := by decide
example : checkedMul Int64.minValue 1 = some Int64.minValue := by decide
example : checkedMul 3037000500 3037000500 = none := by decide
example : checkedMul 3037000499 3037000499 = some 9223372030926249001 := by decide
example : checkedMul (-4294967296) 2147483648 = some Int64.minValue := by decide
example : checkedMul 4294967296 2147483648 = none := by decide
example : satAddI Int64.maxValue 1 = Int64.maxValue := by decide
example : satAddI Int64.minValue (-1) = Int64.minValue := by decide

-- Applying strictness before narrowing recovers a representable edge.
example : edgeWeight Int64.maxValue (-1) .strict = some Int64.maxValue := by decide
example : edgeWeight Int64.maxValue (-1) .inclusive = none := by decide
example : exactDelta Int64.minValue Int64.maxValue .strict = .belowMin := by decide
example : exactDelta Int64.maxValue Int64.minValue .inclusive = .nonNeg (UInt64.ofNat (2^64 - 1)) := by decide
example : edgeWeight Int64.minValue 0 .strict = none := by decide
example : edgeWeight Int64.minValue 0 .inclusive = some Int64.minValue := by decide

example : floorDivPos Int64.minValue 1 = some Int64.minValue := by decide
example : ceilDivPos Int64.minValue 1 = some Int64.minValue := by decide
example : floorDivPos Int64.minValue Int64.maxValue = some (-2) := by decide
example : ceilDivPos Int64.minValue Int64.maxValue = some (-1) := by decide
example : floorDivPos (-4) 3 = some (-2) := by decide
example : ceilDivPos (-4) 3 = some (-1) := by decide
example : floorDivPos 4 3 = some 1 := by decide
example : ceilDivPos 4 3 = some 2 := by decide
example : floorDivPos 3 0 = none := by decide
example : ceilDivPos Int64.minValue (-1) = none := by decide

-- x + 1 < y + 3 and y + 5 ≤ z imply x + 4 ≤ z.
private def gs : List Guard := [⟨0, 1, 1, 3, .strict⟩, ⟨1, 5, 2, 0, .inclusive⟩]

example (v : UInt32 → Int) (facts : ∀ c ∈ gs, c.Holds v) : v 0 + 4 ≤ v 2 := by
  have h := guards_imply (g := ⟨0, 4, 2, 0, .inclusive⟩) (q := ⟨0, 2, -4⟩)
    (ids := [0, 1]) facts (by rfl) (by decide)
  simpa [Guard.Holds] using h

private def impossible := gs ++ [Guard.mk 2 0 0 3 .inclusive]

example : ¬ ∃ v, ∀ c ∈ impossible, c.Holds v :=
  guards_conflict (lim := 3) (ids := [0, 1, 2]) (sum := -1) (steps := 3) (by decide)

end Blood.Prove.Signed.Tests
