import Blood.Compiler.Infer.Unify.Correct

namespace Blood.Compiler.Infer.Unify

/-- Enumerate both kinds of outgoing edges. A link from a variable to
another variable is followed to its root before inspecting the binding. -/
def targets (a : Arena) (row : Ty) : List Nat :=
  match variableOf row with
  | none => row.children
  | some v =>
    let slots := a.table.rows.slots
    match slots[(climb slots slots.length v).index]? with
    | some (.bound t) => [t.index]
    | some (.link _) | some (.unbound ..) | none => []

variable {nodes : List Ty} {a : Arena} {x y : TypeId} {weight : Nat → Nat}

theorem targets_of_edge (edge : Dependency nodes a x y) :
    ∃ row, nodes[y.index]? = some row ∧ x.index ∈ targets a row := by
  cases edge with
  | child hit mem =>
    exact ⟨_, hit, by simpa only [targets, child_plain mem] using mem⟩
  | binding hit path slot =>
    exact ⟨_, hit, by simp [targets, variableOf, path.selected, slot]⟩

/-- A supplied topological numbering is checked against every edge,
including dependencies from earlier transactions. -/
def checksOrder (nodes : List Ty) (a : Arena) (weight : Nat → Nat) : Bool :=
  (List.range nodes.length).all fun i =>
    nodes[i]?.any fun row => (targets a row).all fun j => decide (weight j < weight i)

theorem ordered (ok : checksOrder nodes a weight = true) : Acyclic nodes a := by
  refine Subrelation.wf (r := (measure (fun t : TypeId => weight t.index)).rel) ?_
    (measure _).wf
  intro child parent edge
  obtain ⟨row, hit, mem⟩ := targets_of_edge edge
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  simp only [checksOrder, List.all_eq_true, List.mem_range, Option.any_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨r, atRow, descends⟩ := ok parent.index bound
  cases hit.symm.trans atRow
  exact descends child.index mem

end Blood.Compiler.Infer.Unify
