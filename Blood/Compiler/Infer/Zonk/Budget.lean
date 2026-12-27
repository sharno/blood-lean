import Blood.Compiler.Infer.Zonk.Context

namespace Blood.Compiler.Infer.Zonk.Memo

/-- Charge at most one rebuilt row per original memo key. Stale
values consume no credit, including after a generation wraps. -/
def charged (m : Memo) (i : Nat) : Bool := decide (m.read i ≠ some .fresh)

/-- Only the original prefix can supply keys, independent of the
capacity retained by a reused memo. -/
def visits (m : Memo) (n : Nat) : Nat := (List.range n).countP m.charged

theorem visits_le (m : Memo) (n : Nat) : m.visits n ≤ n := by
  simpa only [visits, List.length_range] using (List.countP_le_length (p := m.charged) (l := List.range n))

variable {m : Memo} {i n : Nat} {slot : Slot}

/-- A write is either the first visit, or replaces one charged entry
by another. In particular leaving a child cannot refund its parent. -/
theorem charge (ok : m.Valid) (room : n ≤ m.seen.length) (inside : i < n)
    (used : slot ≠ .fresh) :
    m.visits n + (if m.read i = some .fresh then 1 else 0) ≤ (m.put i slot).visits n := by
  have fits := Nat.lt_of_lt_of_le inside room
  have keep (l : List Nat) : l.countP m.charged ≤ l.countP (m.put i slot).charged := by
    apply List.countP_mono_left
    intro j _ old
    by_cases h : i = j
    · subst j
      simp [charged, read_put ok fits, used]
    · simpa [charged, read_put ok fits, h] using old
  obtain ⟨xs, ys, eq⟩ := List.append_of_mem (List.mem_range.mpr inside)
  unfold visits
  rw [eq, List.countP_append, List.countP_append, List.countP_cons, List.countP_cons]
  have left := keep xs
  have right := keep ys
  have marked : (m.put i slot).charged i = true := by simp [charged, read_put ok fits, used]
  rw [marked, ite_eq_left rfl]
  by_cases first : m.read i = some .fresh
  · have prev : m.charged i = false := by simp [charged, first]
    rw [prev, ite_eq_right (by decide), ite_eq_left first]
    omega
  · rw [ite_eq_right first]
    split <;> omega

end Blood.Compiler.Infer.Zonk.Memo
