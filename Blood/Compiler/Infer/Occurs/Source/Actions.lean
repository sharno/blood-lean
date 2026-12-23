import Blood.Compiler.Infer.Occurs.Source.Meaning

namespace Blood.Compiler.Infer.Occurs.Source
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Actions Runtime Output)

/-- Every external write goes through this mutable parameter. -/
abbrev Dest (Γ : Scope) := Ref "inf" Kind.state Γ

/-- Side-effecting primitives and calls. -/
inductive Effect : Scope → Option Kind → Type where
  /-- Find the needle. -/
  | find {Γ} (dst : Dest Γ) (x : Term Γ .var) : Effect Γ (some .var)
  /-- Evaluate a root equality after the lookup's effects. -/
  | compare {Γ} (dst : Dest Γ) (x target : Term Γ .var) : Effect Γ (some .bool)
  /-- Compress and resolve a type id. -/
  | resolve {Γ} (dst : Dest Γ) (nodes : Term Γ .types) (id : Term Γ .ty) : Effect Γ (some .ty)
  /-- Ensure space for one stamp per node. -/
  | grow {Γ} (dst : Dest Γ) (n : Term Γ .size) (fill : Term Γ .stamp) : Effect Γ none
  /-- A uniform constant overwrite of the entire mutable vector. -/
  | clear {Γ} (dst : Dest Γ) (name : String) (value : Const .stamp) : Effect Γ none
  /-- Save the next generation. -/
  | gen {Γ} (dst : Dest Γ) (x : Term Γ .stamp) : Effect Γ none
  /-- Set a single visited stamp. -/
  | mark {Γ} (dst : Dest Γ) (i : Term Γ .size) (x : Term Γ .stamp) : Effect Γ none
  /-- Truncate the queue at a specified offset. -/
  | truncate {Γ} (dst : Dest Γ) (i : Term Γ .size) : Effect Γ none
  /-- Append a type to the queue. -/
  | push {Γ} (dst : Dest Γ) (x : Term Γ .ty) : Effect Γ none
  /-- Compound assignment to a local child index. -/
  | increment {Γ name} (dst : Ref name Kind.size Γ) (n : Term Γ .size) : Effect Γ none

/-- The comparison and the standalone call evaluate the same lookup. -/
def findExpr (x : Surface.Expr) : Surface.Expr :=
  .call (.field (.var "InferTable") "find") (.cons (.byMut (.var "inf")) (.cons x .nil))

/-- Preserve mutable arguments, field names and loop binding. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := fun _ _ => Empty
  Op := Effect
  erase := fun
    | .find _ x => findExpr x.erase
    | .compare _ x y => .binary .eq (findExpr x.erase) y.erase
    | .resolve _ xs id => .call (.field (.var "InferTable") "resolve")
        (.cons (.byMut (.var "inf")) (.cons xs.erase (.cons id.erase .nil)))
    | .grow _ n x => .call (.field (.var "compiler") "grow_to")
        (.cons (.byMut (.field (.var "inf") "seen")) (.cons n.erase (.cons x.erase .nil)))
    | .clear _ name x => .forEach name (.byMut (.field (.var "inf") "seen"))
        (.assign name (language.constant x))
    | .gen _ x => .store (.field (.var "inf") "seen_gen") x.erase
    | .mark _ i x => .store (.index (.field (.var "inf") "seen") i.erase) x.erase
    | .truncate _ n => .call (.field (.field (.var "inf") "occurs_work") "truncate")
        (.cons n.erase .nil)
    | .push _ x => .call (.field (.field (.var "inf") "occurs_work") "push") (.cons x.erase .nil)
    | @Effect.increment _ name _ n => .update .add (.var name) n.erase

/-- A checked lookup immediately commits any compression in the caller's
environment before another operand can be evaluated. -/
def find (lib : Library) {Γ : Scope} (dst : Dest Γ) (x : Term Γ .var) (env : Environment Value Γ) :
    Option (Var × Environment Value Γ) := do
  let s := dst.get env
  let (root, t) ← lib.find s.arena.table (← x.eval (meaning lib) env)
  return (root, dst.set { s with arena.table := t } env)

/-- Vector capacity reservation is unobservable. All length changes
follow the actual grow, truncate and push contracts. -/
def act (lib : Library) : {Γ : Scope} → {k : Option Kind} → Effect Γ k → Environment Value Γ →
    Option (Output Value k × Environment Value Γ)
  | _, _, .find dst x, env => find lib dst x env
  | _, _, .compare dst x target, env => do
    let (root, post) ← find lib dst x env
    return (decide (root = (← target.eval (meaning lib) post)), post)
  | _, _, .resolve dst nodes id, env => do
    let s := dst.get env
    let (head, a) ← lib.resolve s.arena (← nodes.eval (meaning lib) env) (← id.eval (meaning lib) env)
    return (head, dst.set { s with arena := a } env)
  | _, _, .grow dst n fill, env => do
    let s := dst.get env
    let seen := s.scratch.seen
    let extra := (← n.eval (meaning lib) env) - seen.length
    let more := List.replicate extra (← fill.eval (meaning lib) env)
    return ((), dst.set { s with scratch.seen := seen ++ more } env)
  | _, _, .clear dst _ x, env =>
    let s := dst.get env
    let value := (meaning lib).constant x
    some ((), dst.set { s with scratch.seen := s.scratch.seen.map (fun _ => value) } env)
  | _, _, .gen dst x, env => do
    let s := dst.get env
    return ((), dst.set { s with scratch.gen := ← x.eval (meaning lib) env } env)
  | _, _, .mark dst i x, env => do
    let s := dst.get env
    let k ← i.eval (meaning lib) env
    let seen := s.scratch.seen
    if k < seen.length then
      return ((), dst.set { s with scratch.seen := seen.set k (← x.eval (meaning lib) env) } env)
    else none
  | _, _, .truncate dst i, env => do
    let s := dst.get env
    let n ← i.eval (meaning lib) env
    return ((), dst.set { s with scratch.work := s.scratch.work.take n } env)
  | _, _, .push dst x, env => do
    let s := dst.get env
    let work := s.scratch.work
    if work.length + 1 < 2^64 then
      return ((), dst.set { s with scratch.work := work ++ [← x.eval (meaning lib) env] } env)
    else none
  | _, _, .increment dst n, env => do
    let next := dst.get env + (← n.eval (meaning lib) env)
    if next < 2^64 then return ((), dst.set next env) else none

/-- The runtime connects all three source-level imports. -/
abbrev runtime (lib : Library) : Runtime actions where
  toMeaning := meaning lib
  items := Empty.elim
  payload := Empty.elim
  act := act lib

end Blood.Compiler.Infer.Occurs.Source
