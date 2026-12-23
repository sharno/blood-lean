import Blood.Compiler.Infer.Bind.Dependency

namespace Blood.Compiler.Infer

variable {nodes : List Ty} {a b c : Arena} {x v r l : Var} {k kl kr : Constraint}
  {t u y z : TypeId} {o : Origin} {row : Ty}

/-- Replacing one free representative by a concrete assignment can also
shorten paths, but changes no other class and no rank. -/
structure Installs (a b : Arena) (r : Var) (t : TypeId) : Prop where
  /-- The old assignments and the new one share the same partition. -/
  classes : Relabel a.table.rows.slots b.table.rows.slots id
  /-- Stable names. -/
  names : b.tys = a.tys
  /-- No rank changes on a concrete assignment. -/
  ranks : b.table.rows.ranks = a.table.rows.ranks
  /-- The one new binding. -/
  assigned : b.table.rows.slots[r.index]? = some (.bound t)
  /-- Only this representative can change its label. -/
  other : ∀ {i : Nat} {slot : Slot}, r.index ≠ i → slot.terminal = true →
    (b.table.rows.slots[i]? = some slot ↔ a.table.rows.slots[i]? = some slot)

namespace Installs

theorem prepend (same : Equivalent a b) (put : Installs b c r t) : Installs a c r t :=
  ⟨same.relabel.trans put.classes, put.names.trans same.tys, put.ranks.trans same.ranks,
    put.assigned, fun other term => (put.other other term).trans (same.terminal term)⟩

theorem ready (put : Installs a b r t) (valid : Ready nodes a) (head : Concrete nodes t) :
    Ready nodes b := by
  refine ⟨put.classes.forest valid.forest, ?_, ?_, ?_⟩
  · intro i v hit
    rw [put.classes.count]
    exact valid.variables hit
  · intro v hv
    rw [put.classes.count] at hv
    rw [put.names]
    exact valid.canonical v hv
  · intro i out hit
    by_cases eq : r.index = i
    · subst i
      obtain rfl := Slot.bound.inj (Option.some.inj (put.assigned.symm.trans hit))
      exact head
    · exact valid.bound ((put.other eq rfl).mp hit)

theorem ranked (put : Installs a b r t) (valid : Forest a.table.rows.slots)
    (ranks : Ranked a) (free : Free a r r k) : Ranked b := by
  refine ⟨by rw [put.ranks, put.classes.count, ranks.aligned],
    by rw [put.classes.count]; exact ranks.size, ?_⟩
  intro v rank root hit
  rw [put.ranks] at hit
  rw [put.classes.identical valid]
  apply ranks.mass _ hit
  by_cases eq : r = v
  · subst v
    obtain ⟨_, _, path, _⟩ := free
    exact path.root
  obtain ⟨s, row, terminal⟩ := root
  exact ⟨s, (put.other (Var.index_ne eq) terminal).mp row, terminal⟩

/-- All members of the old free class now have exactly this concrete target. -/
theorem resolves (put : Installs a b r t) (head : Concrete nodes t) (free : Free a x r k)
    (row : nodes[u.index]? = some (.infer x.index)) : Resolves nodes b u t := by
  obtain ⟨_, _, path, _⟩ := free
  obtain ⟨_, kept⟩ := put.classes.paths path
  obtain ⟨_, target, plain⟩ := head
  exact .bound row kept put.assigned target plain

theorem old (put : Installs a b r t) (free : Free a r r k) (edge : Dependency nodes a u y) :
    Dependency nodes b u y := by
  cases edge with
  | child hit mem => exact .child hit mem
  | @binding _ _ v q _ hit path slot =>
    obtain ⟨_, kept⟩ := put.classes.paths path
    have ne : r ≠ q := by
      rintro rfl
      obtain ⟨_, _, _, h⟩ := free
      rw [h] at slot
      cases Option.some.inj slot
    exact .binding hit kept ((put.other (Var.index_ne ne) rfl).mpr slot)

/-- The only possible new edge goes from a reference to the old free
class to the target. The condition includes indirect aliases. -/
theorem classify (put : Installs a b r t) (valid : Ready nodes a) (free : Free a r r k)
    (edge : Dependency nodes b u y) :
    Dependency nodes a u y ∨ (u = t ∧ Mentions nodes a r y) := by
  cases edge with
  | child hit mem => exact .inl (.child hit mem)
  | @binding _ _ v q _ hit path slot =>
    obtain ⟨_, parent, old⟩ := valid.forest v (valid.variables hit)
    obtain ⟨_, copy⟩ := put.classes.paths old
    have eq := (copy.unique path).2
    simp only [id_eq] at eq
    subst q
    by_cases change : r = parent
    · subst r
      obtain ⟨_, o, _, prior⟩ := free
      exact .inr ⟨Slot.bound.inj (Option.some.inj (slot.symm.trans put.assigned)),
        .here hit ⟨_, o, old, prior⟩⟩
    · exact .inl (.binding hit old ((put.other (Var.index_ne change) rfl).mp slot))

end Installs

/-- Union changes which representative a free variable names. It does
not create a type dependency, even when both old classes were large. -/
theorem Merged.acyclic (merge : Merged nodes a b l r kl kr) (valid : Ready nodes a)
    (wf : Acyclic nodes a) : Acyclic nodes b := by
  obtain ⟨w, _, _, _, _, _, win, relabel⟩ := merge.result
  refine Subrelation.wf (r := Dependency nodes a) ?_ wf
  intro u t edge
  cases edge with
  | child hit mem => exact .child hit mem
  | @binding _ _ v q _ hit path slot =>
    obtain ⟨_, parent, old⟩ := valid.forest v (valid.variables hit)
    obtain ⟨_, kept⟩ := relabel.paths old
    rw [← (kept.unique path).2, identify] at slot
    split at slot
    · rw [win] at slot
      cases Option.some.inj slot
    · exact .binding hit old ((merge.bound _ _).mp slot)

end Blood.Compiler.Infer
