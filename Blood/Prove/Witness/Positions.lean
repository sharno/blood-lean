import Blood.Prove.Witness.Replay

namespace Blood.Prove.Witness

/-- The u64 output field in either variant. -/
def Verdict.position : Verdict → Nat
  | .valid _ k | .reject _ k => k

variable {g : Graph} {q : Query} {indices : List UInt32}

/-- A result after entering the loop lies between the starting offset
and the end of the original vector, inclusive. -/
theorem walk_position (i : Nat) (s : Cursor) :
    i ≤ (walk g q i s indices).position ∧
    (walk g q i s indices).position ≤ i + indices.length := by
  induction indices generalizing i s with
  | nil =>
    rw [walk]
    split
    · simp [Verdict.position]
    split <;> simp [Verdict.position]
  | cons j tail ih =>
    rw [walk, List.length_cons]
    cases advance g s j with
    | error => simp [Verdict.position]
    | ok next =>
      have interval := ih (i+1) next
      dsimp
      omega

/-- Covers every rejection as well as successful paths. -/
theorem replay_position : (replay g q indices).position ≤ indices.length := by
  unfold replay
  split
  · exact Nat.zero_le _
  split
  · split
    · exact Nat.zero_le _
    split <;> exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  simpa using (walk_position (g := g) (q := q) (indices := indices) 0 ⟨q.src, 0⟩).2

/-- Renaming the two cycle-specific errors preserves the position. -/
theorem cycleResult_position (v : Verdict) : (cycleResult v).position = v.position := by
  cases v with
  | valid => rfl
  | reject err => cases err <;> rfl

/-- A cycle diagnostic also fits in the input length. -/
theorem cycle_position : (cycle g indices).position ≤ indices.length := by
  unfold cycle
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  rw [cycleResult_position]
  exact replay_position

end Blood.Prove.Witness
