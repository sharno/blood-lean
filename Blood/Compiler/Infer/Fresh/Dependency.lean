import Blood.Compiler.Infer.Fresh.Ready

namespace Blood.Compiler.Infer.Fresh
open Occurs (State)

variable {nodes : List Ty} {a : Arena} {s : State} {v r : Var} {xs : List Var}
  {t : TypeId} {o : Origin} {k : Constraint}
variable {x y : TypeId}

/-- Publishing a free name creates no outgoing edge, including when
an old child referred to what was then the first missing index. -/
theorem old_edge (old : Ready nodes a)
    (edge : Dependency (nodes ++ [node a]) (publish a o k t) x y) :
    Dependency nodes a x y := by
  cases edge with
  | child hit mem =>
    rcases split_hit hit with prior | ⟨_, rfl⟩
    · exact .child prior mem
    · contradiction
  | @binding _ _ u w _ hit chain slot =>
    rcases split_hit hit with prior | ⟨_, eq⟩
    · obtain ⟨_, _, before⟩ := old.forest u (old.variables prior)
      obtain ⟨_, rfl⟩ := chain.unique (path before)
      exact .binding prior before (old_binding slot)
    · have same : variableId a = u := by
        cases u
        exact congrArg Var.mk (Ty.infer.inj eq)
      subst u
      have singleton := chain.unique (.here root)
      rw [singleton.2] at slot
      have bad := (List.getElem?_eq_some_iff.mp (old_binding slot)).choose
      exact False.elim (Nat.lt_irrefl _ bad)

/-- Old dependencies are not erased by the four pushes either. -/
theorem carry_edge (edge : Dependency nodes a x y) :
    Dependency (nodes ++ [node a]) (publish a o k t) x y := by
  cases edge with
  | child hit mem => exact .child (carry hit _) mem
  | binding hit chain slot => exact .binding (carry hit _) (path chain) (carry slot _)

theorem acyclic (old : Ready nodes a) (valid : Acyclic nodes a) :
    Acyclic (nodes ++ [node a]) (publish a o k t) :=
  Subrelation.wf (r := Dependency nodes a) (old_edge old) valid

end Blood.Compiler.Infer.Fresh
