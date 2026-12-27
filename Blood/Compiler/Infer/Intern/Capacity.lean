import Blood.Compiler.Infer.Intern.Round

namespace Blood.Compiler.Infer.Intern

variable {hash : Hash} {nodes more : List Ty} {bs : Buckets} {row other : Ty}
  {id : TypeId} {f g : Frame} {q : Key} {i j n : Nat} {answer : Answer}

/-- The source load threshold, including exact equality. -/
def Fits (entries cap : Nat) : Prop := entries * 10 ≤ cap * 7

theorem Fits.space {c : Nat} (ok : Fits n c) (pos : 0 < c) : n < c := by
  unfold Fits at ok
  omega

/-- An extra final test is possible after the last allowed doubling. -/
def choose (entries : Nat) : Nat → Nat → Option Nat
  | 0, cap => if entries * 10 > cap * 7 then none else some cap
  | fuel+1, cap =>
    if entries * 10 > cap * 7 then choose entries fuel (cap * 2) else some cap

/-- The chosen capacity is reached by doubling, fits in a word even
after scaling by seven and meets the load threshold. -/
structure Chosen (entries cap : Nat) : Prop extends Capacity cap where
  /-- The final condition is false. -/
  fits : Fits entries cap
  /-- Largest table needed for any u32 type ID. -/
  bounded : cap ≤ 2^33

theorem choose_total {cap fuel : Nat} (enough : Fits n (cap * 2^fuel))
    (power : ∃ e : Nat, cap = 2^e) (limit : cap * 2^fuel ≤ 2^33) :
    ∃ out, choose n fuel cap = some out ∧ Chosen n out := by
  induction fuel generalizing cap with
  | zero =>
    simp at enough limit
    refine ⟨cap, ?_, ⟨⟨power, by omega⟩, enough, limit⟩⟩
    rw [choose, ite_eq_right (Nat.not_lt_of_ge enough)]
  | succ fuel ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm] at limit enough
    rw [choose]
    split
    · obtain ⟨e, rfl⟩ := power
      exact ih enough ⟨e+1, (Nat.pow_succ _ _).symm⟩ limit
    · rename_i ok
      have atMost := Nat.le_mul_of_pos_right (cap * 2) (Nat.two_pow_pos fuel)
      exact ⟨_, rfl, ⟨⟨power, by omega⟩, Nat.le_of_not_lt ok, by omega⟩⟩

/-- Starting at sixteen, twenty-nine doublings suffice even after
inserting a row with the maximum representable ordinal. -/
theorem capacity (fits : n ≤ 2^32) : ∃ cap, choose n 29 16 = some cap ∧ Chosen n cap :=
  choose_total (by unfold Fits; omega) ⟨4, rfl⟩ (by decide)

end Blood.Compiler.Infer.Intern
