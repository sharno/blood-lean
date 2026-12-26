import Blood.Compiler.Infer.Unify.Concrete.Plan

namespace Blood.Compiler.Infer.Unify.Concrete

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

/-- Every structural comparison requests exactly the model's ordered
pairs, and rejecting the head requests no children at all. -/
theorem equations_eq (sigs : Signatures) (rel : Types.Rel) (a b : Ty) :
    (choose sigs rel a b).equations =
      (decompose sigs a b).map (fun xs => (childRel rel a, xs)) := by
  cases a <;> cases b <;> first
    | rfl
    | simp [choose, decompose, childRel, view, Ty.layer, Types.Layer.label,
        Ty.children, Types.Layer.children, children, sameNominal_iff, apply_ite Job.equations,
        apply_dite Job.equations, apply_ite (Option.map _)]
  all_goals split <;> simp_all [Job.equations, Vector.items]
  case' closure.closure.isTrue => split <;> simp_all
  all_goals
    rename_i modes
    exact ⟨arity modes, (Vector.signature (arity modes) _ _).symm⟩

end Blood.Compiler.Infer.Unify.Concrete
