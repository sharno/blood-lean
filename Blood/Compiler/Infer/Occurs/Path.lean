import Blood.Compiler.Infer.Occurs.Correct
import Blood.Compiler.Infer.Union.Spec

namespace Blood.Compiler.Infer

/-- Finite membership derivation. A mention is an unbound variable in
the selected class, possibly below any number of concrete heads. -/
inductive Mentions (nodes : List Ty) (a : Arena) (needle : Var) : TypeId → Prop where
  /-- The current node represents the unbound class. -/
  | here {t : TypeId} {v : Var} {kind : Constraint} (row : nodes[t.index]? = some (.infer v.index))
      (free : Free a v needle kind) : Mentions nodes a needle t
  /-- Resolve one head, then descend into one of its children. -/
  | child {t head : TypeId} {row : Ty} {i : Nat}
      (resolution : Resolves nodes a t head) (hit : nodes[head.index]? = some row)
      (edge : i ∈ row.children) (nested : Mentions nodes a needle ⟨i⟩) : Mentions nodes a needle t

namespace Occurs.Graph
variable {g : Graph} {t u : TypeId}

theorem resolved {k : Nat} (valid : Ready g.nodes g.base) (visible : g.key t < g.nodes.length)
    (eq : g.key t = k) : Resolves g.nodes g.base t ⟨k⟩ := by
  subst k
  by_cases small : t.index < g.nodes.length
  · exact (valid.idempotent small).1
  · simp only [key, Arena.resolve_missing _ (Nat.le_of_not_gt small)] at visible
    contradiction

theorem at_variable (valid : Ready g.nodes g.base) (hit : g.matchesAt (g.key t) = true) :
    Mentions g.nodes g.base g.needle t := by
  have inside : g.key t < g.nodes.length := by
    apply Nat.lt_of_not_le
    intro out
    rw [(missing (g := g) out).2] at hit
    contradiction
  have head := resolved valid inside rfl
  generalize g.key t = k at head hit
  unfold matchesAt at hit
  cases head with
  | concrete row concrete | bound _ _ _ row concrete =>
    simp only [row, Option.bind_some, concrete] at hit
    contradiction
  | @unbound _ v r path o kind row chain slot _ back =>
    have eq := (show (g.base.lookup r).1 = r from Table.lookup (Chain.here chain.root))
    simp [back, variableOf, eq] at hit
    exact .here row (kind := kind) ⟨path, o, hit ▸ chain, hit ▸ slot⟩

theorem above (valid : Ready g.nodes g.base) (edge : u ∈ g.children (g.key t))
    (nested : Mentions g.nodes g.base g.needle u) : Mentions g.nodes g.base g.needle t := by
  rw [children] at edge
  cases found : g.nodes[g.key t]? with
  | none => simp [found] at edge
  | some row =>
    rw [found] at edge
    obtain ⟨i, child, rfl⟩ := List.mem_map.mp edge
    exact .child (resolved valid (List.getElem?_eq_some_iff.mp found).choose rfl) found child nested

/-- Induction over a path lets us move an occurrence witness back to
its start. The converse induction prepends one edge at a time. -/
theorem contains_iff (valid : Ready g.nodes g.base) :
    g.Contains t ↔ Mentions g.nodes g.base g.needle t := by
  constructor
  · rintro ⟨x, path, hit⟩
    have last := at_variable valid hit
    clear hit
    induction path with
    | start => exact last
    | edge _ edge ih => exact ih (above valid edge last)
  · intro mention
    induction mention with
    | @here t v kind row free =>
      obtain ⟨path, o, chain, slot⟩ := free
      obtain ⟨name, canonical, back⟩ := valid.canonical g.needle chain.root.valid
      have head : Resolves g.nodes g.base t name := .unbound row chain slot canonical back
      apply start
      have eq : (g.base.lookup g.needle).1 = g.needle := Table.lookup (.here chain.root)
      simp [matchesAt, key, (head.correct valid).1, back, variableOf, eq]
    | @child t head row i resolution hit edge _ ih =>
      have step : (TypeId.mk i) ∈ g.children (g.key t) := by
        rw [key, (resolution.correct valid).1, children, hit]
        exact List.mem_map.mpr ⟨i, edge, rfl⟩
      obtain ⟨x, path, yes⟩ := ih
      refine ⟨x, ?_, yes⟩
      clear yes
      induction path with
      | start => exact .edge .start step
      | edge _ edge ih => exact .edge ih edge

end Occurs.Graph
end Blood.Compiler.Infer
