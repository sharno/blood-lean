import Blood.Compiler.Infer.Occurs.Path

namespace Blood.Compiler.Infer

variable {nodes : List Ty} {a b c : Arena} {x v r l : Var} {k kl kr : Constraint}
  {t u y z : TypeId} {o : Origin} {row : Ty}

/-- A concrete type has no variable at its head. Children may refer
to unsolved variables or even to absent rows. -/
def Concrete (nodes : List Ty) (t : TypeId) : Prop :=
  ∃ row, nodes[t.index]? = some row ∧ variableOf row = none

/-- One step in the graph whose acyclicity makes a type finite.
Explicit children and variable substitutions are separate edges. -/
inductive Dependency (nodes : List Ty) (a : Arena) : TypeId → TypeId → Prop where
  /-- Descend into any one of the children. -/
  | child {t : TypeId} {row : Ty} {i : Nat} (hit : nodes[t.index]? = some row)
      (member : i ∈ row.children) : Dependency nodes a ⟨i⟩ t
  /-- A reference to *any* member of a bound class follows its binding. -/
  | binding {x t : TypeId} {v r : Var} {path : List Var}
      (hit : nodes[x.index]? = some (.infer v.index)) (chain : Chain a.table.rows.slots v path r)
      (slot : a.table.rows.slots[r.index]? = some (.bound t)) : Dependency nodes a t x

/-- There is no infinite descent by either kind of edge. Inference
variable aliases do not add type constructors and have their own forest. -/
def Acyclic (nodes : List Ty) (a : Arena) : Prop := WellFounded (Dependency nodes a)

theorem Concrete.resolves (head : Concrete nodes t) (a : Arena) : Resolves nodes a t t := by
  obtain ⟨_, hit, plain⟩ := head
  exact .concrete hit plain

theorem Concrete.ne {v : Nat} (head : Concrete nodes t) (hit : nodes[t.index]? = some (.infer v)) :
    False := by
  obtain ⟨_, row, plain⟩ := head
  obtain rfl := Option.some.inj (row.symm.trans hit)
  contradiction

theorem Free.root (h : Free a x r k) : Free a r r k := by
  obtain ⟨_, o, path, hit⟩ := h
  exact ⟨[], o, .here path.root, hit⟩

theorem Free.inside (h : Free a x r k) : x.index < a.table.rows.slots.length := by
  obtain ⟨_, _, path, _⟩ := h
  exact path.valid

theorem Free.unique (h : Free a x r k) (other : Free a x l kl) : r = l ∧ k = kl := by
  obtain ⟨_, _, p, hp⟩ := h
  obtain ⟨_, _, q, hq⟩ := other
  obtain rfl := (p.unique q).2
  exact ⟨rfl, (Slot.unbound.inj (Option.some.inj (hp.symm.trans hq))).2⟩

theorem child_plain {i : Nat} (member : i ∈ row.children) : variableOf row = none := by
  cases h : variableOf row with
  | none => rfl
  | some v =>
    rw [variableOf_iff.mp h] at member
    contradiction

/-- A path through a concrete head lifts through an assignment. This
is the case where the implementation fuses the two graph steps. -/
theorem Dependency.mentions (valid : Ready nodes a) (edge : Dependency nodes a u t)
    (occurs : Mentions nodes a r u) : Mentions nodes a r t := by
  cases edge with
  | child hit mem => exact .child (.concrete hit (child_plain mem)) hit mem occurs
  | binding hit path slot =>
    have concrete : Concrete nodes u := valid.bound slot
    cases occurs with
    | here row => exact False.elim (concrete.ne row)
    | child head row mem nested =>
      obtain rfl := head.unique valid (concrete.resolves a)
      obtain ⟨_, target, plain⟩ := concrete
      exact .child (.bound hit path slot target plain) row mem nested

/-- No class-preserving compression changes which variables a type mentions. -/
theorem Mentions.transport (h : Mentions nodes a r t) (same : Equivalent a b) :
    Mentions nodes b r t := by
  induction h with
  | here hit free => exact .here hit (free.transport same)
  | child head hit mem _ ih => exact .child (head.transport same) hit mem ih

theorem Equivalent.reverse (same : Equivalent a b) (valid : Ready nodes a) :
    Relabel b.table.rows.slots a.table.rows.slots id := by
  refine ⟨same.count.symm, ?_⟩
  intro v xs root path
  obtain ⟨ys, q, old⟩ := valid.forest v (by rw [← same.count]; exact path.valid)
  obtain ⟨_, still⟩ := same.paths old
  exact ⟨ys, (still.unique path).2 ▸ old⟩

theorem Equivalent.mentions (same : Equivalent a b) (valid : Ready nodes a) :
    Mentions nodes b r t ↔ Mentions nodes a r t := by
  refine ⟨?_, fun h => h.transport same⟩
  intro h
  induction h with
  | here hit free =>
    obtain ⟨_, o, path, slot⟩ := free
    obtain ⟨_, old⟩ := (same.reverse valid).paths path
    exact .here hit ⟨_, o, old, (same.terminal rfl).mp slot⟩
  | @child t head row i resolved hit mem _ ih =>
    obtain ⟨other, old⟩ := valid.total resolved.input
    obtain rfl := resolved.unique (valid.equivalent same) (old.transport same)
    exact .child old hit mem ih

theorem Equivalent.acyclic (same : Equivalent a b) (valid : Ready nodes a)
    (wf : Acyclic nodes a) : Acyclic nodes b := by
  refine Subrelation.wf (r := Dependency nodes a) ?_ wf
  intro u t h
  cases h with
  | child hit mem => exact .child hit mem
  | binding hit path slot =>
    obtain ⟨_, old⟩ := (same.reverse valid).paths path
    exact .binding hit old ((same.terminal rfl).mp slot)

end Blood.Compiler.Infer
