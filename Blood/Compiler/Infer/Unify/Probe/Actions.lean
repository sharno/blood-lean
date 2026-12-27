import Blood.Compiler.Infer.Unify.Step.Frame
import Blood.Prove.Source.Typed.Control.Query

namespace Blood.Compiler.Infer.Unify.Probe
open Unify.Source (Kind Scope language meaning)
open Prove.Source (Ref)
open Prove.Source.Typed.Control (Actions Runtime Output)
open Occurs (State)

/-- The diagnostic caller observes the Boolean and the receiver.
Other recursive calls also see the new contents of the private memo. -/
abbrev Answer := Bool × State × Memo

/-- The budget is an explicit argument in both recursive declarations. -/
abbrev Check := State → List Ty → Signatures → Memo → TypeId → TypeId → Nat → Option Answer

/-- A vector call has the same mutable arguments and depth supply. -/
abbrev CheckList := State → List Ty → Signatures → Memo → List Nat → List Nat → Nat →
  Option Answer

/-- Imports used by the three declarations. -/
structure Library where
  /-- Mutable lookup, followed by a pure strip. -/
  resolve : State → List Ty → TypeId → Option (TypeId × State)
  /-- Strip a read view after resolving the top-level type. -/
  strip : List Ty → TypeId → Types.Rel → Option TypeId
  /-- Account for one comparison before looking at the solved set. -/
  spend : Memo → Option (Bool × Memo)
  /-- Scalar comparison. -/
  child : Check
  /-- Ordered short-circuit vector comparison. -/
  list : CheckList

/-- The typed suffix determines which procedure is called. -/
inductive Request (Γ : Scope) where
  /-- The two children. -/
  | child (l r : Source.Term Γ .ty)
  /-- Both vectors of children. -/
  | list (xs ys : Source.Term Γ .ids)

/-- Every mutation names its receiver. -/
inductive Effect : Scope → Option Kind → Type where
  /-- A nested resolver in the second argument of the strip. -/
  | head {Γ} (d : Ref "inf" Kind.state Γ) (ns : Source.Term Γ .types)
      (x : Source.Term Γ .ty) : Effect Γ (some .ty)
  /-- The mutable allowance test. -/
  | spend {Γ} (cache : Ref "seen" Kind.memo Γ) : Effect Γ (some .bool)
  /-- The return value from insert is discarded at the call site. -/
  | insert {Γ} (cache : Ref "seen" Kind.memo Γ) (p : Source.Term Γ .pair) : Effect Γ (some .bool)
  /-- A call that can affect both mutable parameters. -/
  | invoke {Γ} (d : Ref "inf" Kind.state Γ) (ns : Source.Term Γ .types)
      (sigs : Source.Term Γ .sigs) (cache : Ref "seen" Kind.memo Γ)
      (request : Request Γ) (n : Source.Term Γ .size) : Effect Γ (some .bool)

private def call (fn : String) (ns sigs l r budget : Surface.Expr) : Surface.Expr :=
  Source.invoke (.var fn) <| .cons ns <| .cons sigs <| .cons (.byMut (.var "seen")) <|
    .cons l <| .cons r <| .cons budget .nil

/-- Use the ordinary resolver, allowance and set syntax shared with the unifier. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := fun _ _ => Empty
  Op := Effect
  erase := fun
    | .head d ns x => .call (.var "infer_strip_view") <| .cons ns.erase <|
        .cons (Step.actions.erase (.resolve d ns x)) <| .cons (.field (.var "Rel") "Read") .nil
    | .spend cache => Step.actions.erase (.spend cache)
    | .insert cache p => Step.actions.erase (.insert cache p)
    | .invoke _ ns sigs _ (.child l r) n =>
      call "infer_same_read_at" ns.erase sigs.erase l.erase r.erase n.erase
    | .invoke _ ns sigs _ (.list xs ys) n =>
      call "infer_same_read_all_at" ns.erase sigs.erase xs.erase ys.erase n.erase

/-- Evaluate the suffix before calling the selected helper. -/
def Request.eval {Γ : Scope} (lib : Library) (env : Step.Env Γ) (s : State)
    (ns : List Ty) (sigs : Signatures) (m : Memo) (n : Source.Term Γ .size) :
    Request Γ → Option Answer
  | .child l r => do
    lib.child s ns sigs m (← l.eval meaning env) (← r.eval meaning env) (← n.eval meaning env)
  | .list xs ys => do
    lib.list s ns sigs m (← xs.eval meaning env) (← ys.eval meaning env) (← n.eval meaning env)

/-- Even a false child result updates the private cache. -/
def act (lib : Library) : {Γ : Scope} → {k : Option Kind} → Effect Γ k → Step.Env Γ →
    Option (Output Source.Value k × Step.Env Γ)
  | _, _, .head d ns t, env => do
    let nodes ← ns.eval meaning env
    let (x, post) ← lib.resolve (d.get env) nodes (← t.eval meaning env)
    return (← lib.strip nodes x .read, d.set post env)
  | _, _, .spend cache, env => do
    let (answer, next) ← lib.spend (cache.get env)
    return (answer, cache.set next env)
  | _, _, .insert cache p, env => do
    let pair ← p.eval meaning env
    let m := cache.get env
    return (decide (pair ∉ m.solved), cache.set (m.remember pair) env)
  | _, _, .invoke d ns sigs cache request n, env => do
    let (answer, post, next) ← request.eval lib env (d.get env) (← ns.eval meaning env)
      (← sigs.eval meaning env) (cache.get env) n
    return (answer, d.set post (cache.set next env))

/-- No failure payload is available to a diagnostic comparison. -/
abbrev runtime (lib : Library) : Runtime actions where
  toMeaning := meaning
  items := Empty.elim
  payload := Empty.elim
  act := act lib

end Blood.Compiler.Infer.Unify.Probe
