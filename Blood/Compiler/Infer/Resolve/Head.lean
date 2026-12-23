import Blood.Compiler.Infer.Resolve.Invariant

namespace Blood.Compiler.Infer

/-- Definition of the resolved head, independent of hop counts, compression
and the implementation of the loop. A bound root directly names a
non-variable head, without requiring its children to be closed. -/
inductive Resolves (nodes : List Ty) (a : Arena) : TypeId → TypeId → Prop where
  /-- Structurally concrete heads already have their final identity. -/
  | concrete {id : TypeId} {node : Ty} (hit : nodes[id.index]? = some node)
      (head : variableOf node = none) : Resolves nodes a id id
  /-- Unbound classes use the representative's original Infer node. -/
  | unbound {id canonical : TypeId} {v r : Var} {path : List Var} {o k}
      (hit : nodes[id.index]? = some (.infer v.index))
      (chain : Chain a.table.rows.slots v path r)
      (slot : a.table.rows.slots[r.index]? = some (.unbound o k))
      (name : a.tys[r.index]? = some canonical)
      (back : nodes[canonical.index]? = some (.infer r.index)) :
      Resolves nodes a id canonical
  /-- Bound classes use the type assigned to the representative. -/
  | bound {id out : TypeId} {v r : Var} {path : List Var} {node : Ty}
      (hit : nodes[id.index]? = some (.infer v.index))
      (chain : Chain a.table.rows.slots v path r)
      (slot : a.table.rows.slots[r.index]? = some (.bound out))
      (target : nodes[out.index]? = some node) (head : variableOf node = none) :
      Resolves nodes a id out

variable {nodes : List Ty} {a b : Arena} {id out : TypeId}

theorem variableOf_iff {v : Var} {node : Ty} :
    variableOf node = some v ↔ node = .infer v.index := by
  cases node <;> cases v <;> simp [variableOf]

theorem Ready.total (valid : Ready nodes a) (ok : id.index < nodes.length) :
    ∃ out, Resolves nodes a id out := by
  have hit := List.getElem?_eq_getElem ok
  cases h : variableOf nodes[id.index] with
  | none => exact ⟨id, .concrete hit h⟩
  | some v =>
    rw [variableOf_iff.mp h] at hit
    obtain ⟨path, r, chain⟩ := valid.forest v (valid.variables hit)
    obtain ⟨s, slot, endAt⟩ := chain.root
    cases s with
    | link => contradiction
    | unbound =>
      obtain ⟨canonical, name, back⟩ := valid.canonical r chain.root.valid
      exact ⟨canonical, .unbound hit chain slot name back⟩
    | bound out =>
      obtain ⟨node, target, head⟩ := valid.bound slot
      exact ⟨out, .bound hit chain slot target head⟩

namespace Resolves

theorem input (h : Resolves nodes a id out) : id.index < nodes.length := by
  cases h <;> grind [List.getElem?_eq_some_iff]

theorem fixed (h : Resolves nodes a id out) : Resolves nodes a out out := by
  cases h with
  | concrete hit head => exact .concrete hit head
  | unbound _ chain slot name back => exact .unbound back (.here chain.root) slot name back
  | bound _ _ _ target head => exact .concrete target head

theorem output (h : Resolves nodes a id out) : out.index < nodes.length := h.fixed.input

/-- Changing the intermediate links of a class cannot change its head. -/
theorem transport (h : Resolves nodes a id out) (same : Equivalent a b) :
    Resolves nodes b id out := by
  cases h with
  | concrete hit head => exact .concrete hit head
  | unbound hit chain slot name back =>
    obtain ⟨_, kept⟩ := same.paths chain
    exact .unbound hit kept ((same.terminal (s := .unbound ..) rfl).mpr slot)
      (by rw [same.tys]; exact name) back
  | bound hit chain slot target head =>
    obtain ⟨_, kept⟩ := same.paths chain
    exact .bound hit kept ((same.terminal (s := .bound _) rfl).mpr slot) target head

end Resolves

theorem Arena.concrete (a : Arena) {node : Ty} (hit : nodes[id.index]? = some node)
    (head : variableOf node = none) (n : Nat) : walk nodes n a id = (id, a) := by
  cases n <;> simp [walk, hit, next, head]

/-- Lookup preserves the label of the selected root in particular. -/
theorem Arena.rootLabel {v r : Var} {path : List Var}
    (chain : Chain a.table.rows.slots v path r) :
    (a.lookup v).1 = r ∧
      (a.lookup v).2.table.rows.slots[r.index]? = a.table.rows.slots[r.index]? := by
  refine ⟨Table.lookup chain, ?_⟩
  simpa [lookup, chain.excludes chain.root] using Table.changed chain r

theorem Resolves.walk (valid : Ready nodes a) (h : Resolves nodes a id out) (n : Nat) :
    (Arena.walk nodes (n+1) a id).1 = out ∧ Equivalent a (Arena.walk nodes (n+1) a id).2 := by
  cases h with
  | concrete hit head =>
    rw [Arena.concrete a hit head]
    exact ⟨rfl, .refl _⟩
  | @unbound _ v r _ _ _ hit chain slot name _ =>
    obtain ⟨root, same⟩ := Arena.rootLabel chain
    have names : (a.lookup v).2.tys = a.tys := rfl
    have action : a.next id (.infer v.index) = (.done out, (a.lookup v).2) := by
      change ((a.lookup v).2.route id (a.lookup v).1, _) = _
      rw [root, Arena.route, same, slot, names, name]
      rfl
    rw [Arena.walk, hit]
    simp only [action]
    exact ⟨trivial, Arena.lookup_equiv chain⟩
  | @bound _ v r _ _ hit chain slot target head =>
    obtain ⟨root, same⟩ := Arena.rootLabel chain
    obtain ⟨canonical, name, _⟩ := valid.canonical r chain.root.valid
    have names : (a.lookup v).2.tys = a.tys := rfl
    have action : a.next id (.infer v.index) = (.follow out, (a.lookup v).2) := by
      change ((a.lookup v).2.route id (a.lookup v).1, _) = _
      rw [root, Arena.route, same, slot, names, name]
      rfl
    rw [Arena.walk, hit]
    simp only [action, Arena.concrete _ target head]
    exact ⟨trivial, Arena.lookup_equiv chain⟩

theorem Resolves.unique (valid : Ready nodes a) {other : TypeId}
    (x : Resolves nodes a id out) (y : Resolves nodes a id other) : out = other :=
  (x.walk valid 0).1.symm.trans (y.walk valid 0).1

theorem Resolves.correct (valid : Ready nodes a) (h : Resolves nodes a id out) :
    (a.resolve nodes id).1 = out ∧ Equivalent a (a.resolve nodes id).2 := by
  have index := h.input
  unfold Arena.resolve
  cases size : nodes.length + a.table.rows.slots.length with
  | zero => omega
  | succ n => exact h.walk valid n

end Blood.Compiler.Infer
