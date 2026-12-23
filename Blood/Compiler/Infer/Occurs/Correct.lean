import Blood.Compiler.Infer.Occurs.Transition

namespace Blood.Compiler.Infer.Occurs
variable {g : Graph} {first t : TypeId} {s : Scratch} {a : Arena} {i : Nat}

/-- Every queue entry costs one visit and there is one last empty test.
There can be at most one initial entry plus the graph's edge count. -/
theorem scan (valid : Ready g.nodes g.base) (n : Nat) (same : Equivalent g.base a)
    (q : Queue g first i s) (enough : g.capacity < i + n) :
    ∃ result post, State.scan g.nodes g.needle n i ⟨a, s⟩ = some (result, post) ∧
      Answer g first result post ∧ post.scratch.work.length ≤ g.capacity := by
  induction n generalizing i s a with
  | zero =>
    have le := Nat.le_trans q.cursor q.bounded
    omega
  | succ n ih =>
    rw [State.scan]
    by_cases done : i = s.work.length
    · have no := q.exhausted done
      exact ⟨false, ⟨a, s⟩, by simp [done], ⟨same, q.valid, by simp [no]⟩, q.bounded⟩
    have inside : i < s.work.length := by have := q.cursor; omega
    have current := List.getElem?_eq_getElem inside
    have progress := step valid same q current
    cases hit : (State.mk a s).step g.nodes g.needle s.work[i] with
    | mk status post =>
      rw [hit] at progress
      cases status with
      | found => exact ⟨true, post, by simp [done, current, hit], progress⟩
      | advance =>
        obtain ⟨kept, next⟩ := progress
        simpa [done, current, hit] using ih kept next (by omega)

/-- Variable, empty and out-of-bounds inputs take a fast path. All other
inputs start a new generation of the shared scratch table. -/
theorem dispatch (valid : Ready g.nodes g.base) (same : Equivalent g.base a)
    (ok : s.Valid) (fixed : g.key first = first.index) :
    ∃ result post, State.dispatch ⟨a, s⟩ g.nodes g.needle first = some (result, post) ∧
      Answer g first result post ∧ post.scratch.work.length ≤ max s.work.length g.capacity := by
  rw [State.dispatch]
  cases hit : g.nodes[first.index]? with
  | none =>
    obtain ⟨empty, miss⟩ := Graph.missing (g := g) (List.getElem?_eq_none_iff.mp hit)
    have leaf := Graph.leaf (g := g) (t := first) (by rw [fixed, empty])
    exact ⟨false, ⟨a, s⟩, rfl, ⟨same, ok, by rw [leaf, fixed, miss]⟩, Nat.le_max_left _ _⟩
  | some row =>
    dsimp only
    cases var : variableOf row with
    | some v =>
      obtain ⟨eq, kept, label, empty⟩ := lookup_row valid same hit var
      have leaf := Graph.leaf (g := g) (t := first) (by rw [fixed, empty])
      refine ⟨_, _, rfl, ⟨kept, ok, ?_⟩, Nat.le_max_left _ _⟩
      rw [leaf, fixed, label, eq]
    | none =>
      dsimp only
      split
      · rename_i empty
        have noChildren : g.children (g.key first) = [] := by
          rw [fixed, Graph.children, hit]
          simp [List.isEmpty_iff.mp empty]
        have miss : g.matchesAt (g.key first) = false := by
          rw [fixed, Graph.matchesAt, hit, Option.bind_some, var]
        exact ⟨false, ⟨a, s⟩, rfl, ⟨same, ok, by rw [Graph.leaf noChildren, miss]⟩,
          Nat.le_max_left _ _⟩
      · obtain ⟨out, post, ran, answer, short⟩ := scan valid (fuel g.nodes) same
          (Queue.beginWalk ok g first) (by rw [g.fuel_eq]; omega)
        exact ⟨out, post, ran, answer, Nat.le_trans short (Nat.le_max_right _ _)⟩

/-- The graph for a particular query does not change with path compression. -/
def query (nodes : List Ty) (a : Arena) (v : Var) : Graph := ⟨nodes, a, (a.lookup v).1⟩

theorem key_fixed (valid : Ready g.nodes g.base) (t : TypeId) :
    g.key (g.base.resolve g.nodes t).1 = g.key t := by
  by_cases small : t.index < g.nodes.length
  · have head := (valid.idempotent small).1
    have eq := congrArg Prod.fst head.normal
    exact congrArg TypeId.index eq
  · simp only [Graph.key, Arena.resolve_missing _ (Nat.le_of_not_gt small)]

/-- Totality and exactness of the whole search, including root lookup
and initial resolution. No acyclicity assumption is made on the body. -/
theorem correct {nodes : List Ty} {v : Var} (ready : Ready nodes a) (ok : s.Valid)
    (inside : v.index < a.table.rows.slots.length) (ty : TypeId) :
    ∃ result post, State.occurs ⟨a, s⟩ nodes v ty = some (result, post) ∧
      Answer (query nodes a v) ty result post ∧
      post.scratch.work.length ≤ max s.work.length (1 + edges nodes) := by
  let g := query nodes a v
  have valid : Ready g.nodes g.base := ready
  have ab := ready.lookup_equiv inside
  have same := ab.trans ((ready.equivalent ab).resolve_equiv ty)
  have eq := ab.resolve ready ty
  have fixed : g.key ((a.lookup v).2.resolve nodes ty).1 = ((a.lookup v).2.resolve nodes ty).1.index := by
    rw [eq]
    exact key_fixed valid ty
  obtain ⟨out, post, run, answer, length⟩ := dispatch valid same ok fixed
  refine ⟨out, post, run, ⟨answer.same, answer.valid, ?_⟩, ?_⟩
  · have sameKey : g.key ((a.lookup v).2.resolve nodes ty).1 = g.key ty := by
      rw [eq]
      exact key_fixed valid ty
    exact answer.iff_contains.trans (Graph.congr sameKey)
  · rw [g.capacity_eq] at length
    exact length

end Blood.Compiler.Infer.Occurs
