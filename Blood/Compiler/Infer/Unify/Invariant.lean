import Blood.Compiler.Infer.Unify.Capacity

namespace Blood.Compiler.Infer.Unify
open Occurs (State)

/-- Conditions used by the mathematical solver. A dependency may
end at a missing child, which the comparison can diagnose. -/
structure Sound (nodes : List Ty) (s : State) : Prop where
  /-- Every class and binding can be resolved. -/
  ready : Ready nodes s.arena
  /-- Rank increments are justified by class sizes. -/
  ranked : Ranked s.arena
  /-- Old scratch entries are safe for the next generation. -/
  stamps : s.scratch.Valid
  /-- Neither descent nor substitution leads back to a type. -/
  acyclic : Acyclic nodes s.arena

/-- Every recursive call runs inside the mark opened by the wrapper. -/
structure Active (nodes : List Ty) (s : State) : Prop extends Sound nodes s where
  /-- Path compression cannot invalidate a checkpoint. -/
  marked : s.arena.table.marks ≠ []

/-- A failing sibling may have assigned types before it failed. Those
assignments remain valid until the top-level rollback. -/
structure Progress (nodes : List Ty) (s p : State) : Prop extends Active nodes p where
  /-- Old concrete assignments and aliases remain usable. -/
  extendsArena : Extends s.arena p.arena
  /-- Previous entries plus the space reserved for the remaining roots. -/
  trail : trailBound p.arena ≤ trailBound s.arena

variable {nodes : List Ty} {s p q : State} {a b : Arena} {v w : Var}
  {k h : Constraint} {t : TypeId} {out : Response}

theorem Progress.refl (ok : Active nodes s) : Progress nodes s s :=
  ⟨ok, .refl _, Nat.le_refl _⟩

theorem Progress.trans (sp : Progress nodes s p) (pq : Progress nodes p q) :
    Progress nodes s q :=
  ⟨pq.toActive, sp.extendsArena.trans pq.extendsArena, Nat.le_trans pq.trail sp.trail⟩

/-- Opening or closing a mark has no effect on type meaning. -/
theorem Sound.retable (ok : Sound nodes s) {t : Table} (same : t.rows = s.arena.table.rows) :
    Sound nodes (replace s t) := by
  obtain ⟨⟨rows, undo⟩, marks⟩ := t
  change rows = _ at same
  subst rows
  refine ⟨⟨ok.ready.forest, ok.ready.variables, ok.ready.canonical, ok.ready.bound⟩,
    ⟨ok.ranked.aligned, ok.ranked.size, ok.ranked.mass⟩, ok.stamps, ?_⟩
  refine Subrelation.wf (r := Dependency nodes s.arena) ?_ ok.acyclic
  intro x y edge
  cases edge with
  | child hit mem => exact .child hit mem
  | binding hit path slot => exact .binding hit path slot

theorem Sound.enter (ok : Sound nodes s) : Active nodes (enter s) :=
  ⟨ok.retable rfl, by simp [Unify.enter, replace, Table.beginTx]⟩

theorem Active.bind (ok : Active nodes s) (free : Free s.arena v v k)
    (ran : s.bindVar nodes v t = some out)
    (spec : BindSpec nodes s v k t out) : Progress nodes s out.2 := by
  obtain ⟨ready, ranked, acyclic⟩ := spec.binding.invariant ok.ready ok.ranked free
  exact ⟨⟨⟨ready, ranked, spec.stamps, acyclic ok.acyclic⟩,
    spec.edits.changes.marks ▸ ok.marked⟩, Extends.bind spec.binding free,
    bind_bound ok.ready ok.ranked ok.marked free ran⟩

theorem Active.union (ok : Active nodes s) (left : Free s.arena v v k)
    (right : Free s.arena w w h) :
    Progress nodes s ⟨(s.arena.unionVars v w).2, s.scratch⟩ := by
  have spec := Arena.union_correct ok.ready ok.ranked left right
  have edits := s.arena.union_edits v w
  have bound := union_bound ok.ranked left right
  generalize s.arena.unionVars v w = result at spec edits bound ⊢
  obtain ⟨answer, arena⟩ := result
  refine ⟨⟨?_, edits.changes.marks ▸ ok.marked⟩, Extends.union spec left right, bound⟩
  cases answer with
  | ok _ =>
    change Merged nodes s.arena arena v w k h at spec
    exact ⟨spec.ready, spec.ranked, ok.stamps, spec.acyclic ok.ready ok.acyclic⟩
  | error _ =>
    have same : Equivalent s.arena arena := spec.2.1
    exact ⟨ok.ready.equivalent same, ok.ranked.equivalent ok.ready.forest same, ok.stamps,
      same.acyclic ok.ready ok.acyclic⟩

/-- Simultaneous observation of both input heads is justified by
the open mark. The implementation still performs the reads in order. -/
def normalized (a : Arena) (g : Goal) : Goal :=
  g.atPair ⟨norm g.nodes a g.left, norm g.nodes a g.right⟩ g.rel

theorem Active.resolve (g : Goal) (ok : Active g.nodes s) :
    resolvePair s g = (normalized s.arena g, s) := by
  have stable (t : TypeId) : s.resolve g.nodes t = (norm g.nodes s.arena t, s) := by
    simp [State.resolve, (s.arena.resolve_preserves g.nodes t).marked ok.marked, norm]
  simp only [resolvePair, stable, normalized]

/-- A present output of the resolver has an actual resolution derivation. -/
theorem norm_resolves (ok : Ready nodes a) {x : TypeId} {row : Ty}
    (hit : nodes[(norm nodes a x).index]? = some row) : Resolves nodes a x (norm nodes a x) := by
  by_cases valid : x.index < nodes.length
  · exact (ok.idempotent valid).1
  · simp [norm, Arena.resolve_missing a (Nat.le_of_not_gt valid), List.getElem?_eq_none
      (Nat.le_of_not_gt valid)] at hit

end Blood.Compiler.Infer.Unify
