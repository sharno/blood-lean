import Blood.Compiler.Infer.Union.Classes

namespace Blood.Compiler.Infer.Pairing

/-- The caller of union has two distinct unsolved representatives.
A successful literal join specifies the winning slot. -/
structure Joined (p : Pairing) (a : Arena) (next : Option Slot) : Prop extends Loaded p a where
  /-- Retain the original parent origin together with both constraints. -/
  kinds : ∃ op oc pk ck k, p.high.slot = .unbound op pk ∧ p.low.slot = .unbound oc ck ∧
    pk.join ck = some k ∧ (p.winner next).slot = .unbound op k

variable {p : Pairing} {a : Arena} {next : Option Slot} {nodes : List Ty}

theorem plan_unbound {op oc : Origin} {pk ck : Constraint} (hp : p.high.slot = .unbound op pk)
    (hc : p.low.slot = .unbound oc ck) :
    p.plan = match pk.join ck with
      | none => .error ()
      | some k => .ok (if k = pk then none else some (.unbound op k)) := by
  unfold plan
  simp only [hp, hc]
  cases pk.join ck <;> rfl

theorem join (loaded : p.Loaded a) {op oc : Origin} {pk ck : Constraint}
    (hp : p.high.slot = .unbound op pk) (hc : p.low.slot = .unbound oc ck)
    (ok : p.plan = .ok next) : p.Joined a next := by
  rw [plan_unbound hp hc] at ok
  cases matched : pk.join ck with
  | none => rw [matched] at ok; contradiction
  | some k =>
    rw [matched] at ok
    obtain rfl := Except.ok.inj ok
    refine ⟨loaded, op, oc, pk, ck, k, hp, hc, matched, ?_⟩
    by_cases changed : k = pk <;> simp [winner, changed, hp]

namespace Joined

theorem roots (h : p.Joined a next) :
    Root a.table.rows.slots p.parent ∧ Root a.table.rows.slots p.child ∧
    Root (p.attach a next).table.rows.slots p.parent := by
  obtain ⟨op, oc, pk, ck, k, hp, hc, _, hw⟩ := h.kinds
  exact ⟨⟨.unbound op pk, (Rows.read_iff.mp h.parent).1.trans (congrArg some hp), rfl⟩,
    ⟨.unbound oc ck, (Rows.read_iff.mp h.child).1.trans (congrArg some hc), rfl⟩,
    ⟨.unbound op k, (Rows.read_iff.mp (parent_after h.toLoaded next)).1.trans (congrArg some hw),
      rfl⟩⟩

/-- Only the losing root gains an edge. No old edge points through a
changed nonterminal, even in a tree with a shared suffix. -/
theorem relabel (h : p.Joined a next) :
    Relabel a.table.rows.slots (p.attach a next).table.rows.slots p.rename := by
  obtain ⟨left, right, new⟩ := h.roots
  constructor
  · rw [rows h.toLoaded]
    simp [Rows.set]
  intro v xs r path
  induction path with
  | @here r root =>
    unfold rename
    split
    · rename_i equal
      subst r
      exact ⟨_, .via (Rows.read_iff.mp (child_after h.toLoaded next)).1 (.here new)⟩
    · rename_i other
      by_cases eq : p.parent = r
      · subst r
        exact ⟨[], .here new⟩
      · obtain ⟨s, hit, terminal⟩ := root
        exact ⟨[], .here ⟨s, (other_slot h.toLoaded next (Var.index_ne eq)
          (Var.index_ne (Ne.symm other))).trans hit, terminal⟩⟩
  | @via v u _ _ edge _ ih =>
    have neLeft : p.parent ≠ v := by rintro rfl; exact left.not_link edge
    have neRight : p.child ≠ v := by rintro rfl; exact right.not_link edge
    obtain ⟨ys, tail⟩ := ih
    exact ⟨v :: ys, .via ((other_slot h.toLoaded next (Var.index_ne neLeft)
      (Var.index_ne neRight)).trans edge) tail⟩

theorem bound (h : p.Joined a next) (i : Nat) (t : TypeId) :
    (p.attach a next).table.rows.slots[i]? = some (.bound t) ↔
      a.table.rows.slots[i]? = some (.bound t) := by
  obtain ⟨_, _, _, _, _, hp, hc, _, hw⟩ := h.kinds
  by_cases l : p.parent.index = i
  · subst i
    rw [(Rows.read_iff.mp (parent_after h.toLoaded next)).1, (Rows.read_iff.mp h.parent).1, hp, hw]
    simp
  by_cases r : p.child.index = i
  · subst i
    rw [(Rows.read_iff.mp (child_after h.toLoaded next)).1, (Rows.read_iff.mp h.child).1, hc]
    simp
  rw [other_slot h.toLoaded next l r]

theorem ready (h : p.Joined a next) (valid : Ready nodes a) :
    Ready nodes (p.attach a next) := by
  refine ⟨h.relabel.forest valid.forest, ?_, ?_, ?_⟩
  · intro i v hit
    rw [h.relabel.count]
    exact valid.variables hit
  · intro v hv
    rw [h.relabel.count] at hv
    exact valid.canonical v hv
  · intro i t hit
    exact valid.bound ((h.bound i t).mp hit)

end Joined
end Blood.Compiler.Infer.Pairing
