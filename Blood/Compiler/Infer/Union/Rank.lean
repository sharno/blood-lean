import Blood.Compiler.Infer.Union.Link

namespace Blood.Compiler.Infer

/-- Union-by-rank invariant. The physical byte at a representative is
bounded by the number of variables in its class, independently of the
shape of paths after compression. -/
structure Ranked (a : Arena) : Prop where
  /-- Each variable has a rank byte. -/
  aligned : a.table.rows.ranks.length = a.table.rows.slots.length
  /-- All variables fit in the source index type. -/
  size : a.table.rows.slots.length < 2^64
  /-- Raising a rank requires merging two classes of equal rank. -/
  mass : ∀ {v : Var} {k : UInt8}, Root a.table.rows.slots v →
    a.table.rows.ranks[v.index]? = some k → 2^k.toNat ≤ population a.table.rows.slots v

variable {a b : Arena} {v : Var} {k : UInt8} {p : Pairing} {next : Option Slot}

/-- A byte increment at a live root cannot wrap. In fact at most 63
increments on a single representative are possible. -/
theorem Ranked.small (ranked : Ranked a) (root : Root a.table.rows.slots v)
    (hit : a.table.rows.ranks[v.index]? = some k) : k.toNat < 64 := by
  have bound := Nat.le_trans (ranked.mass root hit) (population_le _ _)
  have bad := ranked.size
  apply Nat.lt_of_not_le
  intro large
  have high := Nat.pow_le_pow_right (n := 2) (by decide) large
  exact Nat.not_le_of_gt bad (Nat.le_trans high bound)

theorem Ranked.equivalent (ranked : Ranked a) (valid : Forest a.table.rows.slots)
    (same : Equivalent a b) : Ranked b := by
  refine ⟨by rw [same.ranks, same.count, ranked.aligned], by rw [same.count]; exact ranked.size, ?_⟩
  intro r rank root hit
  obtain ⟨s, slot, terminal⟩ := root
  rw [same.ranks] at hit
  rw [same.relabel.identical valid]
  exact ranked.mass ⟨s, (same.terminal terminal).mp slot, terminal⟩ hit

theorem Ranked.read (ranked : Ranked a) {s : Slot} (hit : a.table.rows.slots[v.index]? = some s) :
    ∃ rank, a.table.rows.read v.index = some ⟨s, rank⟩ := by
  have h : v.index < a.table.rows.ranks.length := by
    rw [ranked.aligned]
    exact (List.getElem?_eq_some_iff.mp hit).choose
  exact ⟨_, Rows.read_iff.mpr ⟨hit, List.getElem?_eq_getElem h⟩⟩

namespace Pairing.Joined

theorem rank_exact (h : p.Joined a next) (ranked : Ranked a) :
    (p.winner next).rank.toNat = p.high.rank.toNat + if p.high.rank = p.low.rank then 1 else 0 := by
  have small := ranked.small h.roots.1 (Rows.read_iff.mp h.parent).2
  unfold winner
  split
  · simp only [UInt8.toNat_add, UInt8.toNat_one]
    exact Nat.mod_eq_of_lt (by omega)
  · simp

/-- Rank increases only on ties, where the two lower bounds add to
the next power of two. This also proves the increment is representable. -/
theorem mass (h : p.Joined a next) (ranked : Ranked a) (valid : Forest a.table.rows.slots) :
    2^(p.winner next).rank.toNat ≤ population (p.attach a next).table.rows.slots p.parent := by
  rw [h.rank_exact ranked, h.relabel.combined valid h.apart]
  have l := ranked.mass h.roots.1 (Rows.read_iff.mp h.parent).2
  have r := ranked.mass h.roots.2.1 (Rows.read_iff.mp h.child).2
  split
  · rename_i equal
    rw [Nat.pow_succ, Nat.mul_two]
    rw [← equal] at r
    exact Nat.add_le_add l r
  · exact Nat.le_trans l (Nat.le_add_right _ _)

/-- The merged forest can be used as input to the next union. -/
theorem ranked (h : p.Joined a next) (before : Ranked a) (valid : Forest a.table.rows.slots) :
    Ranked (p.attach a next) := by
  constructor
  · rw [rows h.toLoaded]
    simp [Rows.set, before.aligned]
  · rw [h.relabel.count]
    exact before.size
  intro v k root hit
  by_cases l : p.parent = v
  · subst v
    obtain rfl := Option.some.inj (hit.symm.trans (Rows.read_iff.mp (parent_after h.toLoaded next)).2)
    exact h.mass before valid
  by_cases c : p.child = v
  · subst v
    exact False.elim (root.not_link (Rows.read_iff.mp (child_after h.toLoaded next)).1)
  rw [other_rank h.toLoaded next (Var.index_ne l) (Var.index_ne c)] at hit
  obtain ⟨s, slot, terminal⟩ := root
  rw [other_slot h.toLoaded next (Var.index_ne l) (Var.index_ne c)] at slot
  rw [h.relabel.unchanged valid l c]
  exact before.mass ⟨s, slot, terminal⟩ hit

end Pairing.Joined
end Blood.Compiler.Infer
