import Blood.Compiler.Infer.Find.Preservation

namespace Blood.Compiler.Infer

/-- A resolution step finishes with an id, or follows a concrete binding. -/
inductive Motion where
  /-- Return the current or canonical type id. -/
  | done (id : TypeId)
  /-- Continue at this type. -/
  | follow (id : TypeId)
deriving DecidableEq, Repr

namespace Arena

/-- Carry changes made by root lookup while keeping original type ids
and expectation origins. -/
def lookup (a : Arena) (v : Var) : Var × Arena :=
  let (root, t) := a.table.find v
  (root, { a with table := t })

/-- Missing canonical identities block even a concrete binding. An
unresolved link after the hop limit takes the same branch as Unbound. -/
def route (a : Arena) (id : TypeId) (root : Var) : Motion :=
  match a.table.rows.slots[root.index]?, a.tys[root.index]? with
  | some (.bound ty), some _ => .follow ty
  | some (.unbound ..), some canonical | some (.link _), some canonical => .done canonical
  | none, _ | some _, none => .done id

/-- Concrete heads stop immediately. Only Infer nodes call find. -/
def next (a : Arena) (id : TypeId) (node : Ty) : Motion × Arena :=
  match variableOf node with
  | none => (.done id, a)
  | some v =>
    let (root, post) := a.lookup v
    (post.route id root, post)

/-- Total procedure on arbitrary data, including cyclic type references. -/
def walk (nodes : List Ty) : Nat → Arena → TypeId → TypeId × Arena
  | 0, a, id => (id, a)
  | n+1, a, id =>
    match nodes[id.index]? with
    | none => (id, a)
    | some node =>
      match a.next id node with
      | (.done out, post) => (out, post)
      | (.follow ty, post) => walk nodes n post ty

/-- The two input tables determine the shared budget. -/
def resolve (a : Arena) (nodes : List Ty) (id : TypeId) : TypeId × Arena :=
  walk nodes (nodes.length + a.table.rows.slots.length) a id

/-- No lookup changes either immutable column or any rollback information. -/
structure Preserved (a b : Arena) : Prop where
  /-- Stable access to canonical variable types. -/
  tys : b.tys = a.tys
  /-- Stable diagnostic provenance. -/
  origins : b.origins = a.origins
  /-- Population of the forest. -/
  count : b.table.rows.slots.length = a.table.rows.slots.length
  /-- Rank information. -/
  ranks : b.table.rows.ranks = a.table.rows.ranks
  /-- Lookup never changes a mark. -/
  marks : b.table.marks = a.table.marks
  /-- Lookup never consumes or extends the undo log. -/
  undo : b.table.undo = a.table.undo
  /-- A checkpoint prevents even path compression. -/
  marked : a.table.marks ≠ [] → b = a

variable {a b c : Arena}

theorem Preserved.refl (a : Arena) : Preserved a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem Preserved.trans (ab : Preserved a b) (bc : Preserved b c) : Preserved a c := by
  refine ⟨bc.tys.trans ab.tys, bc.origins.trans ab.origins, bc.count.trans ab.count,
    bc.ranks.trans ab.ranks, bc.marks.trans ab.marks, bc.undo.trans ab.undo, ?_⟩
  intro h
  exact (bc.marked (ab.marks ▸ h)).trans (ab.marked h)

theorem Preserved.changes (ok : Preserved a b) : Table.Changes a.table b.table := by
  by_cases h : a.table.marks = []
  · exact ⟨ok.marks, fun _ => ok.undo, Nat.le_of_eq (congrArg List.length ok.undo.symm),
      fun active => False.elim (active h)⟩
  · rw [ok.marked h]
    exact Table.Changes.refl _

theorem lookup_preserves (a : Arena) (v : Var) : Preserved a (a.lookup v).2 := by
  obtain ⟨size, ranks, undo, marks⟩ := a.table.find_shape v
  refine ⟨rfl, rfl, size, ranks, marks, undo, ?_⟩
  intro h
  simp [lookup, Table.find_marked h]

theorem next_preserves (a : Arena) (id : TypeId) (node : Ty) : Preserved a (a.next id node).2 := by
  unfold next
  cases variableOf node with
  | none => exact .refl _
  | some v => exact lookup_preserves a v

theorem walk_preserves (nodes : List Ty) (n : Nat) (a : Arena) (id : TypeId) :
    Preserved a (walk nodes n a id).2 := by
  induction n generalizing a id with
  | zero => exact .refl _
  | succ n ih =>
    rw [walk]
    cases nodes[id.index]? with
    | none => exact .refl _
    | some node =>
      simp only
      have keep := next_preserves a id node
      cases h : a.next id node with
      | mk motion post =>
        rw [h] at keep
        cases motion with
        | done => exact keep
        | follow => exact keep.trans (ih _ _)

end Arena
end Blood.Compiler.Infer
