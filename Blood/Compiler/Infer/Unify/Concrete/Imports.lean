import Blood.Compiler.Infer.Unify.Concrete.Equations

namespace Blood.Compiler.Infer.Unify.Concrete
open Occurs (State)
open Unify.Vector (Params)

/-- The mutating callees of a structural comparison. The two loops
receive only their vectors, without the parent IDs. -/
structure Library where
  /-- One level of recursion. -/
  child : Go
  /-- Compare the elements of two vectors. -/
  list : State → List Ty → Signatures → Memo → List Nat → List Nat → Types.Rel → Option Result
  /-- Compare the types of the parameters. -/
  params : State → List Ty → Signatures → Memo → Params → Params → Option Result

/-- Only aligned inputs are required. Both loops must preserve the
complete effect of the first failure, including writes in that child. -/
structure Ready (lib : Library) : Prop where
  /-- Type vector case. -/
  list (g : Goal) (s : State) (m : Memo) {xs ys : List Nat} (aligned : xs.length = ys.length) :
    lib.list s g.nodes g.sigs m xs ys .exact =
      siblings lib.child g .exact (Vector.items xs ys) s m
  /-- Signature parameter case. -/
  params (g : Goal) (s : State) (m : Memo) {ps qs : Params} (aligned : ps.length = qs.length) :
    lib.params s g.nodes g.sigs m ps qs =
      siblings lib.child g .exact (Vector.parameters ps qs) s m

/-- The behavior of one selected arm with arbitrary child implementations. -/
def perform (lib : Library) (g : Goal) (s : State) (m : Memo) : Job → Option Result
  | .reject => some ⟨.error (.mismatch g.left g.right), s, m⟩
  | .accept => some ⟨.ok (), s, m⟩
  | .child p r => lib.child s m (g.atPair p r)
  | .vector xs ys _ => lib.list s g.nodes g.sigs m xs ys .exact
  | .signature ps qs _ p => Vector.follow (lib.params s g.nodes g.sigs m ps qs)
      fun post next => lib.child post next (g.atPair p .exact)

variable {lib : Library} (ok : Ready lib) (g : Goal) (s : State) (m : Memo)
include ok

/-- A signature produces two calls in the source and one ordered list
of pairs in the model. No return comparison runs on a parameter failure. -/
theorem perform_eq (job : Job) : perform lib g s m job =
    match job.equations with
    | none => some ⟨.error (.mismatch g.left g.right), s, m⟩
    | some (rel, pairs) => siblings lib.child g rel pairs s m := by
  cases job with
  | accept | reject => rfl
  | child p rel => exact (Vector.singleton ..).symm
  | vector xs ys h => exact ok.list g s m h
  | signature ps qs modes p =>
    rw [perform, ok.params g s m (arity modes)]
    change _ = siblings lib.child g .exact (Vector.parameters ps qs ++ [p]) s m
    rw [Vector.append]
    exact congrArg (Vector.follow _) (funext fun t => funext fun next => (Vector.singleton ..).symm)

/-- Comparing real constructor fields recovers the same head decision,
child order, relation, diagnostic and final state as decomposition. -/
theorem choose_eq (a b : Ty) :
    perform lib g s m (choose g.sigs g.rel a b) = compareChildren lib.child g s m a b := by
  rw [perform_eq ok, equations_eq, compareChildren]
  cases decompose g.sigs a b <;> rfl

end Blood.Compiler.Infer.Unify.Concrete
