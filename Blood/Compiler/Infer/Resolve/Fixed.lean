import Blood.Compiler.Infer.Resolve.Head

namespace Blood.Compiler.Infer
variable {nodes : List Ty} {a b : Arena} {id out : TypeId} {v : Var}

/-- Reading the representative itself cannot shorten another path. -/
theorem Arena.lookup_root (ok : Root a.table.rows.slots v) : a.lookup v = (v, a) := by
  have found := (Chain.here ok).selected
  have direct (n : Nat) : compress v n v a.table.rows.slots = a.table.rows.slots := by
    cases n <;> simp [compress]
  simp [lookup, Table.find, found, direct]

/-- The resulting head requires no writes on a second visit. -/
theorem Resolves.normal (h : Resolves nodes a id out) : a.resolve nodes out = (out, a) := by
  cases h with
  | concrete hit head | bound _ _ _ hit head =>
    exact Arena.concrete a hit head _
  | @unbound _ _ root _ _ _ _ chain slot name back =>
    have action : a.next out (.infer root.index) = (.done out, a) := by
      change ((a.lookup root).2.route out (a.lookup root).1, (a.lookup root).2) = _
      rw [Arena.lookup_root chain.root]
      simp [Arena.route, slot, name]
    unfold Arena.resolve
    cases nodes.length + a.table.rows.slots.length with
    | zero => rfl
    | succ n => simp [Arena.walk, back, action]

/-- Every successful lookup is a projection onto a fixed point, both
in the input table and after any performed path compression. -/
theorem Ready.idempotent (valid : Ready nodes a) (h : id.index < nodes.length) :
    let (result, post) := a.resolve nodes id
    Resolves nodes a id result ∧ Equivalent a post ∧ Ready nodes post ∧
      post.resolve nodes result = (result, post) := by
  obtain ⟨out, head⟩ := valid.total h
  obtain ⟨value, same⟩ := head.correct valid
  dsimp only
  rw [value]
  exact ⟨head, same, valid.equivalent same, (head.transport same).normal⟩

/-- A malformed type id is returned without any mutation. -/
theorem Arena.resolve_missing (a : Arena) (bad : nodes.length ≤ id.index) :
    a.resolve nodes id = (id, a) := by
  unfold resolve
  cases nodes.length + a.table.rows.slots.length <;>
    simp [walk, List.getElem?_eq_none bad]

/-- The observable resolver is stable under any prior sequence of
class-preserving lookups. -/
theorem Equivalent.resolve (same : Equivalent a b) (valid : Ready nodes a) (id : TypeId) :
    (b.resolve nodes id).1 = (a.resolve nodes id).1 := by
  by_cases inRange : id.index < nodes.length
  · obtain ⟨_, head⟩ := valid.total inRange
    exact ((head.transport same).correct (valid.equivalent same)).1.trans (head.correct valid).1.symm
  · rw [Arena.resolve_missing a (Nat.le_of_not_gt inRange),
      Arena.resolve_missing b (Nat.le_of_not_gt inRange)]

end Blood.Compiler.Infer
