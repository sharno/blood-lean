import Blood.Compiler.Infer.Unify.Actions

/-! The two mutable arguments of infer_unify_go have independent
lifetimes. Every child returns both of them, even when propagating
a failure. A diagnostic comparison has its own private cache. -/
namespace Blood.Compiler.Infer.Unify.Step
open Unify.Source (Kind Scope Failure language meaning)
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Actions Runtime Output)
open Occurs (State)

/-- The two comparison procedures share an argument signature. -/
inductive Comparison where
  /-- The next level of recursion. -/
  | child
  /-- Decompose the two rows, comparing children at the next level. -/
  | concrete

/-- Callee spelling is determined by the procedure tag. -/
def Comparison.name : Comparison → String
  | .child => "infer_unify_go"
  | .concrete => "infer_unify_concrete"

/-- Expose imports independently so that their bodies can be linked
without repeating the proof of control flow. -/
structure Library where
  /-- Observe an ID and pass through lookup effects. -/
  resolve : State → List Ty → TypeId → Option (TypeId × State)
  /-- Merge free roots. -/
  union : State → Var → Var → Option Response
  /-- Bind a free variable. -/
  bind : State → List Ty → Var → TypeId → Option Response
  /-- The mismatch diagnostic imports a separate read comparison. -/
  sameRead : State → List Ty → Signatures → TypeId → TypeId → Option (Bool × State)
  /-- Consume an inline comparison allowance. -/
  spend : Memo → Option (Bool × Memo)
  /-- Child calls can use a smaller depth allowance. -/
  compare : Comparison → Go

/-- A typed vocabulary of mutating calls. -/
inductive Effect : Scope → Option Kind → Type where
  /-- Either resolver call. -/
  | resolve {Γ} (d : Ref "inf" Kind.state Γ) (ns : Source.Term Γ .types) (x : Source.Term Γ .ty) :
      Effect Γ (some .ty)
  /-- Two variable IDs. -/
  | union {Γ} (d : Ref "inf" Kind.state Γ) (x y : Source.Term Γ .var) : Effect Γ (some .outcome)
  /-- A variable ID and a type ID. -/
  | bind {Γ} (d : Ref "inf" Kind.state Γ) (ns : Source.Term Γ .types) (v : Source.Term Γ .var)
      (t : Source.Term Γ .ty) : Effect Γ (some .outcome)
  /-- The read probe never sees the caller's solved set. -/
  | sameRead {Γ} (d : Ref "inf" Kind.state Γ) (ns : Source.Term Γ .types) (sigs : Source.Term Γ .sigs)
      (x y : Source.Term Γ .ty) : Effect Γ (some .bool)
  /-- Spend at most one slot. -/
  | spend {Γ} (cache : Ref "seen" Kind.memo Γ) : Effect Γ (some .bool)
  /-- Record an exact pair after all its children have succeeded. -/
  | insert {Γ} (cache : Ref "seen" Kind.memo Γ) (p : Source.Term Γ .pair) : Effect Γ (some .bool)
  /-- The inference state and memo are both mutable. -/
  | compare {Γ} (which : Comparison) (d : Ref "inf" Kind.state Γ) (ns : Source.Term Γ .types)
      (sigs : Source.Term Γ .sigs) (cache : Ref "seen" Kind.memo Γ) (x y : Source.Term Γ .ty)
      (rel : Source.Term Γ .rel) : Effect Γ (some .outcome)

/-- Every call has the original argument order and passing modes. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := Failure
  Op := Effect
  erase := fun
    | .resolve _ ns x => Source.invoke (.field (.var "InferTable") "resolve")
        (.cons ns.erase (.cons x.erase .nil))
    | .union _ x y => Source.invoke (.field (.var "InferTable") "union_vars")
        (.cons x.erase (.cons y.erase .nil))
    | .bind _ ns v t => Source.invoke (.field (.var "InferTable") "bind_var")
        (.cons ns.erase (.cons v.erase (.cons t.erase .nil)))
    | .sameRead _ ns sigs x y => Source.invoke (.var "infer_same_read")
        (.cons ns.erase (.cons sigs.erase (.cons x.erase (.cons y.erase .nil))))
    | .spend _ => .call (.var "infer_memoize_pair") (.cons (.byMut (.var "seen")) .nil)
    | .insert _ p => .call (.field (.field (.var "seen") "solved") "insert") (.cons p.erase .nil)
    | .compare which _ ns sigs _ x y rel => Source.invoke (.var which.name) <|
        .cons ns.erase <| .cons sigs.erase <| .cons (.byMut (.var "seen")) <|
        .cons x.erase <| .cons y.erase <| .cons rel.erase .nil

/-- Propagate the modified receiver even if the returned value is a
typed error. An unsupported operation yields no execution. -/
def act (lib : Library) : {Γ : Scope} → {k : Option Kind} → Effect Γ k → Environment Source.Value Γ →
    Option (Output Source.Value k × Environment Source.Value Γ)
  | _, _, .resolve d ns x, env => do
    let (t, post) ← lib.resolve (d.get env) (← ns.eval meaning env) (← x.eval meaning env)
    return (t, d.set post env)
  | _, _, .union d x y, env => do
    let (answer, post) ← lib.union (d.get env) (← x.eval meaning env) (← y.eval meaning env)
    return (answer, d.set post env)
  | _, _, .bind d ns v t, env => do
    let (answer, post) ← lib.bind (d.get env) (← ns.eval meaning env)
      (← v.eval meaning env) (← t.eval meaning env)
    return (answer, d.set post env)
  | _, _, .sameRead d ns sigs x y, env => do
    let (answer, post) ← lib.sameRead (d.get env) (← ns.eval meaning env)
      (← sigs.eval meaning env) (← x.eval meaning env) (← y.eval meaning env)
    return (answer, d.set post env)
  | _, _, .spend cache, env => do
    let (answer, next) ← lib.spend (cache.get env)
    return (answer, cache.set next env)
  | _, _, .insert cache p, env => do
    let pair ← p.eval meaning env
    let m := cache.get env
    return (decide (pair ∉ m.solved), cache.set (m.remember pair) env)
  | _, _, .compare which d ns sigs cache x y rel, env => do
    let out ← lib.compare which (d.get env) (cache.get env)
      ⟨← ns.eval meaning env, ← sigs.eval meaning env, ← x.eval meaning env,
        ← y.eval meaning env, ← rel.eval meaning env⟩
    return (out.answer, d.set out.state (cache.set out.memo env))

/-- Project the typed error solely from a fallible call. -/
abbrev runtime (lib : Library) : Runtime actions where
  toMeaning := meaning
  items := Empty.elim
  payload := fun
    | .reason, .ok () => none
    | .reason, .error e => some e
  act := act lib

end Blood.Compiler.Infer.Unify.Step
