import Blood.Compiler.Infer.Bind.Cycle
import Blood.Compiler.Infer.Bind.Write

namespace Blood.Compiler.Infer

variable {nodes : List Ty} {a b c : Arena} {x v r l : Var} {k kl kr : Constraint}
  {t u y z : TypeId} {o : Origin} {row : Ty}

/-- The four possible outcomes of binding a free class. Each refers
to the original table and diagnostic IDs, before lookup or compression. -/
inductive Binding (nodes : List Ty) (a : Arena) (r : Var) (k : Constraint) (ty : TypeId) :
    Except UnifyErr Unit → Arena → Prop where
  /-- A missing type produces the canonical left ID and the invalid right ID. -/
  | missing {b : Arena} (outside : nodes.length ≤ ty.index) (same : Equivalent a b) :
      Binding nodes a r k ty (.error (.mismatch (a.name r) ty)) b
  /-- The target resolves to another free class. All union outcomes apply. -/
  | merge {b : Arena} {target : TypeId} {other : Var} {constraint : Constraint}
      {result : Except UnifyErr Unit} (head : Resolves nodes a ty target)
      (hit : nodes[target.index]? = some (.infer other.index))
      (free : Free a other other constraint)
      (union : UnionSpec nodes a r other k constraint (result, b)) :
      Binding nodes a r k ty result b
  /-- Rejecting an occurrence can only compress paths. -/
  | cycle {b : Arena} {target : TypeId} (head : Resolves nodes a ty target) (plain : Concrete nodes target)
      (occurs : Mentions nodes a r target) (same : Equivalent a b) :
      Binding nodes a r k ty (.error (.cycle r target)) b
  /-- A concrete assignment replaces the one free label. -/
  | bound {b : Arena} {target : TypeId} (head : Resolves nodes a ty target) (plain : Concrete nodes target)
      (absent : ¬ Mentions nodes a r target) (put : Installs a b r target) :
      Binding nodes a r k ty (.ok ()) b

/-- Semantic and transactional guarantees for one complete bind operation. -/
structure BindSpec (nodes : List Ty) (s : Occurs.State) (r : Var) (k : Constraint) (ty : TypeId)
    (out : Response) : Prop where
  /-- Errors and assignments are specified independently of the implementation. -/
  binding : Binding nodes s.arena r k ty out.1 out.2.arena
  /-- At most two saved rows including the union case. -/
  edits : s.arena.Edits out.2.arena 2
  /-- Scratch remains reusable even after an error. -/
  stamps : out.2.scratch.Valid

namespace Binding
variable {result : Except UnifyErr Unit} {err : UnifyErr}

theorem failed (proof : Binding nodes a r k t (.error err) b) : Equivalent a b := by
  cases proof with
  | missing _ same | cycle _ _ _ same => exact same
  | merge _ _ _ union => exact union.2.1

theorem invariant (proof : Binding nodes a r k t result b) (ready : Ready nodes a)
    (ranks : Ranked a) (free : Free a r r k) :
    Ready nodes b ∧ Ranked b ∧ (Acyclic nodes a → Acyclic nodes b) := by
  cases result with
  | error e =>
    have same := proof.failed
    exact ⟨ready.equivalent same, ranks.equivalent ready.forest same, same.acyclic ready⟩
  | ok u =>
    cases proof with
    | merge _ _ _ merge =>
      exact ⟨merge.ready, merge.ranked, merge.acyclic ready⟩
    | bound _ plain absent put =>
      exact ⟨put.ready ready plain, put.ranked ready.forest ranks free,
        fun wf => put.acyclic ready free wf absent⟩

/-- The rejected hypothetical write would create a nonempty cycle
even if the search encountered the variable through another binding. -/
theorem infinite (proof : Binding nodes a r k u (.error (.cycle l t)) b)
    (ranks : Ranked a) (free : Free a r r k) : l = r ∧ ¬ Acyclic nodes (a.install r t) := by
  cases proof with
  | cycle _ _ mention => exact ⟨rfl, (Arena.installs ranks free t).impossible free mention⟩
  | merge _ _ _ union => cases union.1

end Binding
end Blood.Compiler.Infer
