import Blood.Compiler.Infer.Bind.Solved

/-! Monotonicity of class membership and of assignments. A later child of
an equation may merge free classes or bind one of them, but it cannot
withdraw an earlier equality. -/
namespace Blood.Compiler.Infer.Unify

/-- A new representative for every old class, with every previous
concrete target preserved. The new representative need not be free. -/
def Extends (a b : Arena) : Prop :=
  ∃ f, Relabel a.table.rows.slots b.table.rows.slots f ∧
    ∀ {r : Var} {t : TypeId}, a.table.rows.slots[r.index]? = some (.bound t) →
      b.table.rows.slots[(f r).index]? = some (.bound t)

/-- Resolution as an observation, without the path-compression effects. -/
def norm (nodes : List Ty) (a : Arena) (x : TypeId) : TypeId := (a.resolve nodes x).1

variable {nodes : List Ty} {a b c : Arena} {r l v : Var} {t x y : TypeId} {k h : Constraint}

theorem Extends.ofEquiv (same : Equivalent a b) : Extends a b :=
  ⟨id, same.relabel, fun hit => (same.terminal rfl).mpr hit⟩

theorem Extends.refl (a : Arena) : Extends a a := ofEquiv (.refl _)

theorem Extends.trans (ab : Extends a b) (bc : Extends b c) : Extends a c := by
  obtain ⟨f, first, old⟩ := ab
  obtain ⟨g, next, kept⟩ := bc
  exact ⟨g ∘ f, first.trans next, fun hit => kept (old hit)⟩

private theorem Free.other (free : Free a v r k)
    (prior : a.table.rows.slots[l.index]? = some (.bound t)) : r ≠ l := by
  rintro rfl
  obtain ⟨_, _, _, slot⟩ := free
  rw [slot] at prior
  cases prior

theorem Extends.install (put : Installs a b r t) (free : Free a r r k) : Extends a b := by
  refine ⟨id, put.classes, ?_⟩
  intro q u hit
  exact (put.other (Var.index_ne (Free.other free hit)) rfl).mpr hit

theorem Extends.merge (joined : Merged nodes a b l r k h)
    (left : Free a l l k) (right : Free a r r h) : Extends a b := by
  obtain ⟨w, _, _, _, _, _, _, classes⟩ := joined.result
  refine ⟨identify l r w, classes, ?_⟩
  intro q u hit
  have other : ¬ (q = l ∨ q = r) :=
    not_or_intro (Free.other left hit).symm (Free.other right hit).symm
  rw [identify, ite_eq_right other]
  exact (joined.bound _ _).mpr hit

theorem Extends.union {answer : Except UnifyErr Unit}
    (spec : UnionSpec nodes a l r k h (answer, b))
    (left : Free a l l k) (right : Free a r r h) : Extends a b := by
  cases answer with
  | ok _ => exact merge spec left right
  | error _ => exact ofEquiv spec.2.1

theorem Extends.bind {answer : Except UnifyErr Unit}
    (spec : Binding nodes a r k t answer b) (free : Free a r r k) : Extends a b := by
  cases spec with
  | missing _ same | cycle _ _ _ same => exact ofEquiv same
  | merge _ _ other joined => exact union joined free other
  | bound _ _ _ put => exact install put free

/-- Previously traversed edges survive every later sibling comparison.
This is stronger than preservation of acyclicity alone. -/
theorem Extends.edge (ab : Extends a b) (edge : Dependency nodes a x y) :
    Dependency nodes b x y := by
  cases edge with
  | child hit mem => exact .child hit mem
  | binding hit path slot =>
    obtain ⟨_, classes, keep⟩ := ab
    obtain ⟨_, kept⟩ := classes.paths path
    exact .binding hit kept (keep slot)

theorem norm_hit (valid : Ready nodes a) (r : Resolves nodes a x t) : norm nodes a x = t :=
  (r.correct valid).1

theorem norm_fixed (plain : Concrete nodes t) (a : Arena) : norm nodes a t = t := by
  rw [norm, (plain.resolves a).normal]

/-- Aliases of the same root resolve identically, regardless of its
present label or how many links separate them. -/
theorem norm_alias (valid : Ready nodes a) {u : Var} {xs ys : List Var}
    (hx : nodes[x.index]? = some (.infer v.index)) (hy : nodes[y.index]? = some (.infer u.index))
    (p : Chain a.table.rows.slots v xs r) (q : Chain a.table.rows.slots u ys r) :
    norm nodes a x = norm nodes a y := by
  obtain ⟨slot, hit, endAt⟩ := p.root
  cases slot with
  | link _ => contradiction
  | unbound =>
    obtain ⟨_, canonical, back⟩ := valid.canonical r p.root.valid
    exact (norm_hit valid (.unbound hx p hit canonical back)).trans
      (norm_hit valid (.unbound hy q hit canonical back)).symm
  | bound t =>
    obtain ⟨_, row, plain⟩ := valid.bound hit
    exact (norm_hit valid (.bound hx p hit row plain)).trans
      (norm_hit valid (.bound hy q hit row plain)).symm

/-- An ID may be normalized early, before a later sibling assigns its
free class. Normalizing that result again has the same final meaning. -/
theorem Extends.renormalize (ab : Extends a b) (source : Ready nodes a) (target : Ready nodes b)
    (x : TypeId) : norm nodes b (norm nodes a x) = norm nodes b x := by
  by_cases inRange : x.index < nodes.length
  · obtain ⟨t, resolves⟩ := source.total inRange
    rw [norm_hit source resolves]
    obtain ⟨_, classes, keep⟩ := ab
    cases resolves with
    | concrete => rfl
    | unbound hit path _ _ back =>
      obtain ⟨_, root⟩ := classes.paths (.here path.root)
      obtain ⟨_, kept⟩ := classes.paths path
      exact norm_alias target back hit root kept
    | bound hit path slot row plain =>
      obtain ⟨_, kept⟩ := classes.paths path
      rw [norm_fixed ⟨_, row, plain⟩, norm_hit target (.bound hit kept (keep slot) row plain)]
  · rw [show norm nodes a x = x by rw [norm, Arena.resolve_missing a (Nat.le_of_not_gt inRange)]]

end Blood.Compiler.Infer.Unify
