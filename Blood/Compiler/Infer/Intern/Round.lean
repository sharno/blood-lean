import Blood.Compiler.Infer.Intern.Model

namespace Blood.Compiler.Infer.Intern

variable {hash : Hash} {nodes more : List Ty} {bs : Buckets} {row other : Ty}
  {id : TypeId} {f g : Frame} {q : Key} {i j n : Nat} {answer : Answer}

/-- Power-of-two buckets, with room for the increment before masking. -/
structure Capacity (n : Nat) : Prop where
  /-- The low-bit mask computes a modulus. -/
  power : ∃ e : Nat, n = 2^e
  /-- The largest legal bucket plus one still fits a u64. -/
  word : n < 2^64

theorem Capacity.pos (c : Capacity n) : 0 < n := by
  obtain ⟨e, eq⟩ := c.power
  rw [eq]
  exact Nat.two_pow_pos _

theorem Capacity.mod (c : Capacity n) (i : Nat) : mask n i = i % n := by
  obtain ⟨_, rfl⟩ := c.power
  exact Nat.and_two_pow_sub_one_eq_mod ..

theorem Capacity.lt (c : Capacity n) (i : Nat) : mask n i < n :=
  (c.mod i).symm ▸ Nat.mod_lt _ c.pos

theorem Capacity.self (c : Capacity n) (inside : i < n) : mask n i = i :=
  (c.mod i).trans (Nat.mod_eq_of_lt inside)

theorem Capacity.advance (c : Capacity n) (i d : Nat) :
    mask n (mask n (i + 1) + d) = mask n (i + (d + 1)) := by
  rw [c.mod, c.mod, Nat.mod_add_mod, c.mod, Nat.add_assoc, Nat.add_comm 1]

/-- Starting anywhere inside the array, a complete revolution visits
every bucket. This holds even if every node shares one hash. -/
theorem Capacity.reaches (c : Capacity n) (start : i < n) (target : j < n) :
    ∃ d < n, mask n (i + d) = j := by
  by_cases h : i ≤ j
  · refine ⟨j - i, by omega, ?_⟩
    rw [Nat.add_sub_of_le h, c.self target]
  · refine ⟨n - i + j, by omega, ?_⟩
    rw [c.mod, show i + (n - i + j) = n + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt target]

/-- Count physical entries, independently of the number of duplicate rows. -/
def used (bs : Buckets) : Nat := bs.countP Option.isSome

theorem hole (space : used bs < bs.length) : ∃ i : Nat, bs[i]? = some none := by
  apply List.mem_iff_getElem?.mp
  apply Classical.byContradiction
  intro full
  have all : used bs = bs.length := by
    apply List.countP_eq_length.mpr
    intro x mem
    cases x with
    | none => contradiction
    | some => rfl
  exact Nat.ne_of_lt space all

theorem used_set (empty : bs[i]? = some none) (id : TypeId) :
    used (bs.set i (some id)) = used bs + 1 := by
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp empty
  simp [used, List.countP_set inside, eq]

end Blood.Compiler.Infer.Intern
