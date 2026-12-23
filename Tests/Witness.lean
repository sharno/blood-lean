import Blood.Prove.Witness.Sound

namespace Blood.Prove.Witness.Tests

-- Same prefix and inactive last constraint as the first upstream example.
private def sample : Graph :=
  ⟨[⟨0, 1, 2⟩, ⟨1, 2, 3⟩, ⟨2, 3, -1⟩, ⟨3, 0, 10⟩, ⟨0, 3, -100⟩], 4, 4⟩

example : replay sample ⟨0, 3, 99⟩ [0, 1, 2] = .valid 4 3 := by decide
example : replay sample ⟨0, 3, 3⟩ [0, 1, 2] = .reject .boundExceeded 3 := by decide
example : replay sample ⟨0, 3, 4⟩ [0, 2] = .reject .brokenChain 1 := by decide
example : replay sample ⟨0, 3, 4⟩ [0, 1] = .reject .wrongDest 2 := by decide
example : replay sample ⟨0, 3, 4⟩ [4] = .reject .edgeOutOfRange 0 := by decide
example : replay sample ⟨0, 3, 4⟩ [0, 1, 0xffffffff] = .reject .edgeOutOfRange 2 := by decide
example : replay {sample with limit := 3} ⟨0, 2, 4⟩ [0, 1, 2] = .reject .nodeOutOfRange 2 :=
  by decide

-- Reflexivity bypasses the endpoint check only for an empty witness.
example : replay ⟨[], 0, 0⟩ ⟨99, 99, 0⟩ [] = .valid 0 0 := by decide
example : replay ⟨[], 0, 0⟩ ⟨99, 99, -1⟩ [] = .reject .emptyBoundExceeded 0 := by decide
example : replay ⟨[], 0, 0⟩ ⟨99, 99, 0⟩ [0] = .reject .nodeOutOfRange 0 := by decide
example : replay ⟨[], 1, 0⟩ ⟨99, 99, 0⟩ [] = .reject .edgeOutOfRange 0 := by decide
example : check [⟨0xffffffff, 1, 2⟩] 1 ⟨0xffffffff, 1, 2⟩ [0] = true := by decide

example : cycle sample [] = .reject .cycleEmpty 0 := by decide
example : cycle sample [0, 1, 2] = .reject .cycleNotClosed 3 := by decide
example : cycle sample [0, 1, 2, 3] = .reject .cycleNotNegative 4 := by decide
example : cycle sample [4, 3] = .reject .edgeOutOfRange 0 := by decide
example : cycle {sample with active := 5} [4, 3] = .valid (-90) 2 := by decide
example : ¬ ∃ ρ, Satisfies sample.edges 5 ρ :=
  cycle_unsatisfiable (g := {sample with active := 5}) (indices := [4, 3])
    (sum := -90) (steps := 2) (by decide)

-- A final sum in range does not repair a failed intermediate addition.
private def weights (a b c : Int64) : Graph :=
  ⟨[⟨0, 1, a⟩, ⟨1, 2, b⟩, ⟨2, 0, c⟩], 3, 3⟩

example : cycle (weights Int64.minValue (-1) 1) [0, 1, 2] = .reject .weightOverflow 1 := by decide
example : cycle (weights Int64.maxValue 1 (-1)) [0, 1, 2] = .reject .weightOverflow 1 := by decide
example : cycle (weights Int64.maxValue Int64.minValue 0) [0, 1, 2] = .valid (-1) 3 := by decide
example : cycle (weights Int64.minValue 0 0) [0, 1, 2] = .valid Int64.minValue 3 := by decide

end Blood.Prove.Witness.Tests
