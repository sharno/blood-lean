import Blood.Compiler.Infer.Resolve.Model

namespace Blood.Compiler.Infer

/-- A validated variable table. Bindings point to concrete heads.
Their children may still contain unsolved variables. -/
structure Ready (nodes : List Ty) (a : Arena) : Prop where
  /-- Every link chain has a representative. -/
  forest : Forest a.table.rows.slots
  /-- All variable references in the body have a slot. -/
  variables : ∀ {i v : Nat}, nodes[i]? = some (.infer v) → v < a.table.rows.slots.length
  /-- Canonical variable ids refer back to the exact variable. -/
  canonical : ∀ v : Var, v.index < a.table.rows.slots.length →
    ∃ t, a.tys[v.index]? = some t ∧ nodes[t.index]? = some (.infer v.index)
  /-- Every concrete binding is immediately resolvable. -/
  bound : ∀ {i : Nat} {t : TypeId}, a.table.rows.slots[i]? = some (.bound t) →
    ∃ node, nodes[t.index]? = some node ∧ variableOf node = none

/-- Preservation of the variable equivalence classes and their root
labels. The actual intermediate parent links need not be equal. -/
structure Equivalent (a b : Arena) : Prop extends Arena.Preserved a b where
  /-- Every old root is reached by all its old members. -/
  paths : ∀ {v xs r}, Chain a.table.rows.slots v xs r →
    ∃ ys, Chain b.table.rows.slots v ys r
  /-- No terminal state is lost, changed or created. -/
  terminal : ∀ {i : Nat} {s : Slot}, s.terminal = true →
    (b.table.rows.slots[i]? = some s ↔ a.table.rows.slots[i]? = some s)

variable {nodes : List Ty} {a b c : Arena}

theorem Equivalent.refl (a : Arena) : Equivalent a a :=
  ⟨.refl _, fun path => ⟨_, path⟩, fun _ => Iff.rfl⟩

theorem Equivalent.trans (ab : Equivalent a b) (bc : Equivalent b c) : Equivalent a c := by
  refine ⟨ab.toPreserved.trans bc.toPreserved, ?_, fun h => (bc.terminal h).trans (ab.terminal h)⟩
  intro v xs r path
  obtain ⟨_, next⟩ := ab.paths path
  exact bc.paths next

theorem Ready.equivalent (valid : Ready nodes a) (same : Equivalent a b) : Ready nodes b := by
  constructor
  · intro v hv
    rw [same.count] at hv
    obtain ⟨_, r, path⟩ := valid.forest v hv
    obtain ⟨ys, kept⟩ := same.paths path
    exact ⟨ys, r, kept⟩
  · intro i v node
    rw [same.count]
    exact valid.variables node
  · intro v hv
    rw [same.count] at hv
    rw [same.tys]
    exact valid.canonical v hv
  · intro i t hit
    exact valid.bound ((same.terminal (s := .bound t) rfl).mp hit)

theorem Arena.lookup_equiv {v : Var} {xs : List Var} {r : Var}
    (path : Chain a.table.rows.slots v xs r) : Equivalent a (a.lookup v).2 := by
  refine ⟨lookup_preserves a v, ?_, ?_⟩
  · intro u ys q old
    obtain ⟨zs, kept, _⟩ := Table.preserves path old
    exact ⟨zs, kept⟩
  · intro i s terminal
    have atRow := Table.changed path ⟨i⟩
    change (a.table.find v).2.rows.slots[i]? = some s ↔ _
    rw [atRow]
    split
    · rename_i changed
      constructor
      · intro hit
        obtain rfl := Option.some.inj hit
        contradiction
      · intro hit
        have endAt : Root a.table.rows.slots ⟨i⟩ := ⟨s, hit, terminal⟩
        exact False.elim (path.excludes endAt (of_decide_eq_true (Bool.and_eq_true_iff.mp changed).2))
    · exact Iff.rfl

/-- All subsequent root lookups agree, including after many compositions. -/
theorem Equivalent.lookup (same : Equivalent a b) (valid : Ready nodes a) (v : Var)
    (hv : v.index < a.table.rows.slots.length) :
    (b.lookup v).1 = (a.lookup v).1 := by
  obtain ⟨_, _, path⟩ := valid.forest v hv
  obtain ⟨_, kept⟩ := same.paths path
  exact (Table.lookup kept).trans (Table.lookup path).symm

end Blood.Compiler.Infer
