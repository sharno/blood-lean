import Blood.Compiler.Infer.Union.Write

namespace Blood.Compiler.Infer

/-- The change in representatives describes the entire new partition,
including classes that neither argument belongs to. -/
structure Relabel (before after : List Slot) (f : Var → Var) : Prop where
  /-- No variables appear or disappear. -/
  count : after.length = before.length
  /-- Each old path has a corresponding new one. -/
  paths : ∀ {v xs r}, Chain before v xs r → ∃ ys, Chain after v ys (f r)

/-- The number of distinct variable indices in this class. -/
def population (s : List Slot) (r : Var) : Nat :=
  (List.range s.length).countP (fun i => decide (climb s s.length ⟨i⟩ = r))

variable {s t u : List Slot} {f g : Var → Var} {a b : Arena} {p : Pairing}

theorem population_le (s : List Slot) (r : Var) : population s r ≤ s.length := by
  unfold population
  exact Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range)

theorem Equivalent.relabel (h : Equivalent a b) : Relabel a.table.rows.slots b.table.rows.slots id :=
  ⟨h.count, h.paths⟩

namespace Relabel

theorem trans (h : Relabel s t f) (k : Relabel t u g) : Relabel s u (g ∘ f) := by
  refine ⟨k.count.trans h.count, ?_⟩
  intro v xs r path
  obtain ⟨_, kept⟩ := h.paths path
  exact k.paths kept

theorem forest (h : Relabel s t f) (valid : Forest s) : Forest t := by
  intro v hit
  rw [h.count] at hit
  obtain ⟨_, r, path⟩ := valid v hit
  obtain ⟨ys, kept⟩ := h.paths path
  exact ⟨ys, f r, kept⟩

theorem repr (h : Relabel s t f) (valid : Forest s) (v : Var) (hit : v.index < s.length) :
    climb t t.length v = f (climb s s.length v) := by
  obtain ⟨_, _, path⟩ := valid v hit
  obtain ⟨_, kept⟩ := h.paths path
  rw [kept.selected, path.selected]

/-- Count preimages in the old partition. An old representative appears
as many times as it has members. -/
theorem fibers (h : Relabel s t f) (valid : Forest s) (r : Var) :
    population t r = (List.range s.length).countP
      (fun i => decide (f (climb s s.length ⟨i⟩) = r)) := by
  unfold population
  conv => lhs; arg 2; rw [h.count]
  apply List.countP_congr
  intro i hi
  rw [h.repr valid ⟨i⟩ (List.mem_range.mp hi)]

theorem identical (h : Relabel s t id) (valid : Forest s) (r : Var) :
    population t r = population s r := h.fibers valid r

theorem unchanged (h : Relabel s t p.rename) (valid : Forest s) {r : Var} (l : p.parent ≠ r)
    (c : p.child ≠ r) : population t r = population s r := by
  rw [h.fibers valid, population]
  apply List.countP_congr
  intro i _
  simp only [decide_eq_true_eq, Pairing.rename]
  split
  · rename_i hit
    simp [hit, l, c]
  · simp

private theorem count_union (l : List Nat) (k : Nat → Var) (apart : p.parent ≠ p.child) :
    l.countP (fun i => decide (p.rename (k i) = p.parent)) =
      l.countP (fun i => decide (k i = p.parent)) + l.countP (fun i => decide (k i = p.child)) := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    by_cases eq : k i = p.child
    · simp [Pairing.rename, eq, Ne.symm apart, Nat.add_assoc]
    · simp [Pairing.rename, eq]
      omega

/-- Disjoint classes add their sizes exactly. -/
theorem combined (h : Relabel s t p.rename) (valid : Forest s) (apart : p.parent ≠ p.child) :
    population t p.parent = population s p.parent + population s p.child := by
  rw [h.fibers valid]
  exact count_union _ (fun i => climb s s.length ⟨i⟩) apart

theorem removed (h : Relabel s t p.rename) (valid : Forest s) (apart : p.parent ≠ p.child) :
    population t p.child = 0 := by
  rw [h.fibers valid]
  have empty : (fun i => decide (p.rename (climb s s.length ⟨i⟩) = p.child)) =
      (fun _ : Nat => false) := by
    funext i
    simp only [Pairing.rename]
    split <;> simp_all
  rw [empty]
  simp

end Relabel
end Blood.Compiler.Infer
