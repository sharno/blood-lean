import Blood.Compiler.Infer.Union.Effects

namespace Blood.Compiler.Infer

/-- An unsolved equivalence class, with its representative and current
literal constraint. The input need not be its own representative. -/
def Free (a : Arena) (x r : Var) (k : Constraint) : Prop :=
  ∃ path o, Chain a.table.rows.slots x path r ∧ a.table.rows.slots[r.index]? = some (.unbound o k)

/-- The quotient identifying precisely two representatives. -/
def identify (l r winner q : Var) : Var := if q = l ∨ q = r then winner else q

/-- A successful union preserves all concrete assignments, merges exactly
two classes (possibly the same one), and keeps the winning origin. -/
structure Merged (nodes : List Ty) (a b : Arena) (l r : Var) (kl kr : Constraint) : Prop where
  /-- Subsequent calls can use exactly the same table invariants. -/
  ready : Ready nodes b
  /-- The rank invariant is inductive. -/
  ranked : Ranked b
  /-- No concrete binding changes. -/
  bound : ∀ (i : Nat) (t : TypeId), b.table.rows.slots[i]? = some (.bound t) ↔
    a.table.rows.slots[i]? = some (.bound t)
  /-- The winner keeps its literal value on a family tie. -/
  result : ∃ winner k o prior,
    ((winner = l ∧ prior = kl ∧ kl.join kr = some k) ∨
      (winner = r ∧ prior = kr ∧ kr.join kl = some k)) ∧
    a.table.rows.slots[winner.index]? = some (.unbound o prior) ∧
    b.table.rows.slots[winner.index]? = some (.unbound o k) ∧
    Relabel a.table.rows.slots b.table.rows.slots (identify l r winner)

/-- A mismatch names the *original* argument roots, independently of
which would have won. Only compression effects are possible on failure. -/
def UnionSpec (nodes : List Ty) (a : Arena) (l r : Var) (kl kr : Constraint) : Attempt → Prop
  | (.ok (), b) => Merged nodes a b l r kl kr
  | (.error err, b) => err = .mismatch (a.name l) (a.name r) ∧ Equivalent a b ∧
    ¬ ∃ f, kl.allows f ∧ kr.allows f

variable {nodes : List Ty} {a b c : Arena} {l r x y winner : Var} {kl kr : Constraint}

theorem Free.transport (free : Free a x l kl) (same : Equivalent a b) : Free b x l kl := by
  obtain ⟨_, origin, path, slot⟩ := free
  obtain ⟨_, kept⟩ := same.paths path
  exact ⟨_, origin, kept, (same.terminal rfl).mpr slot⟩

theorem Free.lookup (free : Free a x l kl) :
    (a.lookup x).1 = l ∧ Equivalent a (a.lookup x).2 := by
  obtain ⟨_, _, path, _⟩ := free
  exact ⟨Table.lookup path, Arena.lookup_equiv path⟩

theorem identify_same (l : Var) : identify l l l = id := by
  funext x
  by_cases eq : x = l <;> simp [identify, eq]

theorem identify_comm (l r w : Var) : identify l r w = identify r l w := by
  funext x
  simp only [identify, or_comm]

/-- An explicit no-spurious-equalities theorem, including when both
arguments were already members of the same class. -/
theorem identify_eq (win : winner = l ∨ winner = r) :
    identify l r winner x = identify l r winner y ↔
    x = y ∨ (x = l ∧ y = r) ∨ (x = r ∧ y = l) := by
  unfold identify
  grind

theorem Merged.comm (merged : Merged nodes a b l r kl kr) : Merged nodes a b r l kr kl := by
  obtain ⟨w, k, o, prior, which, old, slot, paths⟩ := merged.result
  exact ⟨merged.ready, merged.ranked, merged.bound, w, k, o, prior, which.symm, old, slot,
    by rw [identify_comm]; exact paths⟩

theorem UnionSpec.prepend (same : Equivalent a b) {out : Attempt}
    (proof : UnionSpec nodes b l r kl kr out) : UnionSpec nodes a l r kl kr out := by
  obtain ⟨result, post⟩ := out
  cases result with
  | error err =>
    obtain ⟨eq, equiv, bad⟩ := proof
    exact ⟨by simp only [eq, Arena.name, same.tys], same.trans equiv, bad⟩
  | ok u =>
    change Merged nodes b post l r kl kr at proof
    obtain ⟨w, k, o, prior, which, old, slot, paths⟩ := proof.result
    exact ⟨proof.ready, proof.ranked, fun i t => (proof.bound i t).trans (same.terminal rfl),
      w, k, o, prior, which, (same.terminal rfl).mp old, slot, same.relabel.trans paths⟩

theorem Merged.exact (merged : Merged nodes a b l r kl kr) (valid : Ready nodes a)
    (hx : x.index < a.table.rows.slots.length) (hy : y.index < a.table.rows.slots.length) :
    let left := (a.lookup x).1
    let right := (a.lookup y).1
    (b.lookup x).1 = (b.lookup y).1 ↔
      left = right ∨ (left = l ∧ right = r) ∨ (left = r ∧ right = l) := by
  obtain ⟨w, _, _, _, which, _, _, paths⟩ := merged.result
  have win : w = l ∨ w = r := which.imp And.left And.left
  simp only [Arena.lookup, Table.find_root]
  rw [paths.repr valid.forest x hx, paths.repr valid.forest y hy, identify_eq win]

theorem Merged.families (merged : Merged nodes a b l r kl kr) :
    ∃ (w : Var) (o : Origin) (k : Constraint), b.table.rows.slots[w.index]? = some (.unbound o k) ∧
      ∀ f, k.allows f ↔ kl.allows f ∧ kr.allows f := by
  obtain ⟨w, k, o, _, which, _, slot, _⟩ := merged.result
  refine ⟨w, o, k, slot, ?_⟩
  rcases which with ⟨_, _, joined⟩ | ⟨_, _, joined⟩
  · exact Constraint.intersection joined
  · exact fun f => (Constraint.intersection joined f).trans and_comm

end Blood.Compiler.Infer
