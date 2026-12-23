import Blood.Compiler.Infer.Union.Spec

namespace Blood.Compiler.Infer

variable {nodes : List Ty} {a : Arena} {x y l r : Var} {kl kr : Constraint}
  {op oc : Origin} {p : Pairing} {next : Option Slot}

theorem Pairing.identifies (p : Pairing) : identify p.parent p.child p.parent = p.rename := by
  funext q
  unfold identify rename
  grind

theorem Pairing.merged (ready : Ready nodes a) (ranked : Ranked a) (loaded : p.Loaded a)
    (hp : p.high.slot = .unbound op kl) (hc : p.low.slot = .unbound oc kr)
    (ok : p.plan = .ok next) : Merged nodes a (p.attach a next) p.parent p.child kl kr := by
  have joined := join loaded hp hc ok
  obtain ⟨o, o', h, c, k, heq, ceq, matched, new⟩ := joined.kinds
  obtain ⟨rfl, rfl⟩ := Slot.unbound.inj (hp.symm.trans heq)
  obtain ⟨rfl, rfl⟩ := Slot.unbound.inj (hc.symm.trans ceq)
  refine ⟨joined.ready ready, joined.ranked ranked ready.forest, joined.bound, p.parent, k, op,
    kl, Or.inl ⟨rfl, rfl, matched⟩, ?_, ?_, ?_⟩
  · exact (Rows.read_iff.mp loaded.parent).1.trans (congrArg some hp)
  · exact (Rows.read_iff.mp (parent_after loaded next)).1.trans (congrArg some new)
  · rw [identifies]
    exact joined.relabel

theorem Pairing.incompatible (hp : p.high.slot = .unbound op kl) (hc : p.low.slot = .unbound oc kr)
    (failed : p.plan = .error ()) : ¬ ∃ f, kl.allows f ∧ kr.allows f := by
  rw [plan_unbound hp hc] at failed
  intro common
  obtain ⟨_, joined⟩ := (Constraint.compatible kl kr).mpr common
  rw [joined] at failed
  contradiction

theorem Arena.distinct (ready : Ready nodes a) (ranked : Ranked a) (ne : l ≠ r)
    (left : a.table.rows.slots[l.index]? = some (.unbound op kl))
    (right : a.table.rows.slots[r.index]? = some (.unbound oc kr)) :
    UnionSpec nodes a l r kl kr (a.unionRoots l r) := by
  obtain ⟨lr, lrHit⟩ := ranked.read left
  obtain ⟨rr, rrHit⟩ := ranked.read right
  have loaded := Pairing.loaded ne lrHit rrHit
  unfold unionRoots
  rw [ite_eq_right ne, lrHit, rrHit]
  simp only [combine]
  unfold Pairing.order at loaded ⊢
  split at loaded
  · rename_i loses
    rw [ite_eq_left loses]
    split
    · rename_i failed
      have bad := Pairing.incompatible (p := ⟨r, l, ⟨.unbound oc kr, rr⟩, ⟨.unbound op kl, lr⟩⟩)
        rfl rfl failed
      exact ⟨rfl, .refl _, fun ⟨f, h, k⟩ => bad ⟨f, k, h⟩⟩
    · rename_i next ok
      exact (Pairing.merged ready ranked loaded rfl rfl ok).comm
  · rename_i wins
    rw [ite_eq_right wins]
    split
    · rename_i failed
      exact ⟨rfl, .refl _, Pairing.incompatible rfl rfl failed⟩
    · rename_i next ok
      exact Pairing.merged ready ranked loaded rfl rfl ok

theorem Arena.roots_correct (ready : Ready nodes a) (ranked : Ranked a)
    (left : Free a x l kl) (right : Free a y r kr) :
    UnionSpec nodes a l r kl kr (a.unionRoots l r) := by
  obtain ⟨_, o, _, hl⟩ := left
  obtain ⟨_, _, _, hr⟩ := right
  by_cases eq : l = r
  · subst r
    obtain ⟨rfl, rfl⟩ := Slot.unbound.inj (Option.some.inj (hl.symm.trans hr))
    rw [unionRoots, ite_eq_left rfl]
    exact ⟨ready, ranked, fun _ _ => Iff.rfl, l, kl, o, kl,
      Or.inl ⟨rfl, rfl, by cases kl <;> rfl⟩, hl, hl, by rw [identify_same]; exact (Equivalent.refl a).relabel⟩
  · exact distinct ready ranked eq hl hr

/-- The complete union operation, including both path-compressing
lookups, has the specified class, error and literal semantics. -/
theorem Arena.union_correct (ready : Ready nodes a) (ranked : Ranked a)
    (left : Free a x l kl) (right : Free a y r kr) :
    UnionSpec nodes a l r kl kr (a.unionVars x y) := by
  obtain ⟨one, ab⟩ := left.lookup
  obtain ⟨two, bc⟩ := (right.transport ab).lookup
  have same := ab.trans bc
  simp only [unionVars, one, two]
  exact UnionSpec.prepend same (roots_correct (ready.equivalent same)
    (ranked.equivalent ready.forest same) (left.transport same) (right.transport same))

end Blood.Compiler.Infer
