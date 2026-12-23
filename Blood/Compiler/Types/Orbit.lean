/-! Finite orbits for the checker's two-cursor view walk. A terminal node
stays put in `point`; the algorithm checks for termination before comparing
the cursors, so a terminal node is never mistaken for a cycle. -/
namespace Blood.Compiler.Types.Floyd

/-- Follow `n` edges, stopping at the first missing successor. -/
def point (f : Nat → Option Nat) (start : Nat) : Nat → Nat
  | 0 => start
  | n + 1 =>
    let here := point f start n
    (f here).getD here

variable {f : Nat → Option Nat} {x i j k n : Nat}

theorem point_add (f : Nat → Option Nat) (x i j : Nat) :
    point f x (i + j) = point f (point f x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, point.eq_2, point.eq_2, ih]

theorem point_step {y : Nat} (next : f x = some y) (n : Nat) :
    point f x (n + 1) = point f y n := by
  rw [Nat.add_comm, point_add]
  simp [point, next]

theorem stationary (stop : f (point f x i) = none) (le : i ≤ j) :
    point f x j = point f x i := by
  induction le with
  | refl => rfl
  | step h ih => simp only [point, ih, stop, Option.getD_none]

/-- Reaching the same node twice forces equality after any common suffix. -/
theorem advance (same : point f x i = point f x j) (n : Nat) :
    point f x (i + n) = point f x (j + n) := by
  rw [point_add, point_add, same]

private theorem periodic (same : point f x i = point f x (i + k)) (after : i ≤ j) (r : Nat) :
    point f x j = point f x (j + k * r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := advance same (j + k * r - i)
    rw [show i + (j + k * r - i) = j + k * r by omega,
        show i + k + (j + k * r - i) = j + k * r + k by omega] at h
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.trans h

/-- Choose the last multiple of the period at or before the second visit.
At that positive time the fast cursor is a whole number of periods ahead. -/
theorem multiple (same : point f x i = point f x j) (lt : i < j) :
    ∃ t, 0 < t ∧ t ≤ j ∧ point f x t = point f x (t + t) := by
  let p := j - i
  have pos : p > 0 := by omega
  have mod := Nat.mod_lt j pos
  have eq := Nat.mod_add_div j p
  have repeated : point f x i = point f x (i + p) := by rwa [show i + p = j by omega]
  refine ⟨p * (j / p), by omega, by omega, ?_⟩
  exact periodic repeated (by omega) (j / p)

/-- If the first n+1 positions are in an n-row table, two collide. -/
theorem meeting (present : ∀ t ≤ n, point f x t < n) :
    ∃ t, 0 < t ∧ t ≤ n ∧ point f x t = point f x (t + t) := by
  apply Classical.byContradiction
  intro never
  let xs := (List.range (n + 1)).map (point f x)
  have bound : xs ⊆ List.range n := by
    intro y mem
    obtain ⟨i, idx, rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (present i (Nat.le_of_lt_succ (List.mem_range.mp idx)))
  have unique : xs.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb lt eq
    simp only [xs, List.getElem_map, List.getElem_range] at eq
    obtain ⟨t, nz, le, meet⟩ := multiple eq lt
    simp only [xs, List.length_map, List.length_range] at hb
    exact never ⟨t, nz, by omega, meet⟩
  have size := unique.length_le_of_subset bound
  simp [xs] at size
  omega

/-- A nonterminal fast cursor which has met the slow one cannot later
terminate. This includes arbitrarily long tails into the cycle. -/
theorem endless (met : point f x i = point f x j) (lt : i < j)
    (ran : ∀ t < j, f (point f x t) ≠ none) (t : Nat) : f (point f x t) ≠ none := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases before : t < j
    · exact ran t before
    · have back := advance met (t - j)
      rw [show j + (t - j) = t by omega] at back
      rw [← back]
      exact ih _ (by omega)

end Blood.Compiler.Types.Floyd
