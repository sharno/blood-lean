import Blood.Compiler.Infer.Unify.Concrete.Imports
import Blood.Compiler.Infer.Unify.Step.Frame

namespace Blood.Compiler.Infer.Unify.Concrete
open Unify.Source (Kind Scope Failure language meaning)
open Prove.Source (Ref)
open Prove.Source.Typed.Control (Actions Runtime Output)
open Occurs (State)

/-- The common prefix of the three calls is followed by a different
typed argument list for each procedure. -/
inductive Request (Γ : Scope) where
  /-- One type equation. -/
  | child (x y : Source.Term Γ .ty) (rel : Source.Term Γ .rel)
  /-- One equation per item. -/
  | list (xs ys : Source.Term Γ .ids) (rel : Source.Term Γ .rel)
  /-- The caller already checked binders. -/
  | params (ps qs : Source.Term Γ .params)

/-- Both references in the shared prefix are passed by mutable reference. -/
inductive Effect : Scope → Option Kind → Type where
  /-- Supply each required argument in its original scope. -/
  | invoke {Γ} (inf : Ref "inf" Kind.state Γ) (ns : Source.Term Γ .types) (sigs : Source.Term Γ .sigs)
      (cache : Ref "seen" Kind.memo Γ) (request : Request Γ) : Effect Γ (some .outcome)

private def render {Γ : Scope} (ns : Source.Term Γ .types) (sigs : Source.Term Γ .sigs)
    (fn : String) (args : Surface.Args) : Surface.Expr :=
  Source.invoke (.var fn) <| .cons ns.erase <| .cons sigs.erase <| .cons (.byMut (.var "seen")) args

/-- The source contains a question mark after each of these calls. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := Failure
  Op := Effect
  erase := fun
    | .invoke _ ns sigs _ (.child x y rel) =>
      render ns sigs "infer_unify_go" (.cons x.erase (.cons y.erase (.cons rel.erase .nil)))
    | .invoke _ ns sigs _ (.list xs ys rel) =>
      render ns sigs "infer_unify_list" (.cons xs.erase (.cons ys.erase (.cons rel.erase .nil)))
    | .invoke _ ns sigs _ (.params ps qs) =>
      render ns sigs "infer_unify_params" (.cons ps.erase (.cons qs.erase .nil))

/-- Evaluate the remaining arguments in source order. -/
def Request.eval {Γ : Scope} (lib : Library) (env : Step.Env Γ) (s : State) (ns : List Ty)
    (sigs : Signatures) (m : Memo) : Request Γ → Option Result
  | .child x y rel => do
    lib.child s m ⟨ns, sigs, ← x.eval meaning env, ← y.eval meaning env, ← rel.eval meaning env⟩
  | .list xs ys rel => do
    lib.list s ns sigs m (← xs.eval meaning env) (← ys.eval meaning env) (← rel.eval meaning env)
  | .params ps qs => do
    lib.params s ns sigs m (← ps.eval meaning env) (← qs.eval meaning env)

/-- Reinstall both mutable parameters even when the result is a diagnostic. -/
def act (lib : Library) : {Γ : Scope} → {k : Option Kind} → Effect Γ k → Step.Env Γ →
    Option (Output Source.Value k × Step.Env Γ)
  | _, _, .invoke d ns sigs cache request, env => do
    let out ← request.eval lib env (d.get env) (← ns.eval meaning env) (← sigs.eval meaning env)
      (cache.get env)
    return (out.answer, d.set out.state (cache.set out.memo env))

/-- Only a typed failure can be propagated. -/
abbrev runtime (lib : Library) : Runtime actions where
  toMeaning := meaning
  items := Empty.elim
  payload := fun
    | .reason, .ok () => none
    | .reason, .error e => some e
  act := act lib

end Blood.Compiler.Infer.Unify.Concrete
