import Blood.Prove.Source.Typed.Control.Eval

/-! Boolean expressions with effects. Pattern bindings can be used by
the next operand of a conjunction. A short circuit prevents that operand
from reading or mutating its arguments. -/
namespace Blood.Prove.Source.Typed.Control
variable {L : Language} {A : Actions L}

mutual
/-- A Boolean expression can update its enclosing environment. -/
inductive Query (A : Actions L) : L.Scope → Type where
  /-- Pure final test. -/
  | term {Γ} (x : Term L Γ L.truth) : Query A Γ
  /-- Call through the typed mutable arguments. -/
  | call {Γ} (op : A.Op Γ (some L.truth)) : Query A Γ
  /-- A pattern and its dependent tests, with no subsequent effects. -/
  | matchesGuard {Γ Δ} (g : Guard L Γ Δ) : Query A Γ
  /-- Only the right operand can see the pattern bindings. -/
  | andGuard {Γ Δ} (g : Guard L Γ Δ) (right : Query A (Δ ++ Γ)) : Query A Γ
  /-- A pure test protects an effectful expression. -/
  | andThen {Γ} (x : Term L Γ L.truth) (right : Query A Γ) : Query A Γ
  /-- A value-producing match. -/
  | casesOf {Γ k} (x : Term L Γ k) (arms : QueryArms A Γ k) : Query A Γ
  /-- Stop on the first negative answer and otherwise return true. -/
  | every {Γ} (name : String) (lo hi : Term L Γ L.size)
      (op : A.Op ((name, L.size) :: Γ) (some L.truth)) : Query A Γ

/-- Each body sees its own pattern's fields and the outer variables. -/
inductive QueryArms (A : Actions L) : L.Scope → L.Kind → Type where
  /-- Failure to match any arm has no execution. -/
  | nil {Γ k} : QueryArms A Γ k
  /-- Try the next arm on a mismatch alone. -/
  | cons {Γ k Δ} (p : L.Pattern k Δ) (body : Query A (Δ ++ Γ))
      (more : QueryArms A Γ k) : QueryArms A Γ k
end

namespace Query

mutual
/-- Preserve grouping and the explicit loop fallback. -/
def erase {Γ : L.Scope} : Query A Γ → Surface.Expr
  | .term x => x.erase
  | .call op => A.erase op
  | .matchesGuard g => g.erase
  | .andGuard g right => .binary .and g.erase right.erase
  | .andThen x right => .binary .and x.erase right.erase
  | .casesOf x arms => .casesOf x.erase (eraseQueryArms arms)
  | .every name lo hi op => .loopElse (.rangeLoop name none lo.erase hi.erase
      (.branch (.unary .not (A.erase op)) (.breakWith (.var "false")) .skip)) (.var "true")

/-- Names and order are part of the checked syntax. -/
def eraseQueryArms {Γ : L.Scope} {k : L.Kind} : QueryArms A Γ k → Surface.Arms
  | .nil => .nil
  | .cons p body more => .cons (L.pattern p) body.erase (eraseQueryArms more)
end

/-- A failing iteration returns its own post-state. A failed call
has no post-state and stops the loop without producing a Boolean. -/
def all {σ : Type} (step : Nat → σ → Option (Bool × σ)) : Nat → Nat → σ → Option (Bool × σ)
  | _, 0, s => some (true, s)
  | i, n+1, s => do
    let (yes, post) ← step i s
    if yes then all step (i+1) n post else return (false, post)

/-- Interpret the same loop through ordinary range control. The exit
state includes the effects of the test that produced a break. -/
theorem all_range {σ : Type} (step : Nat → σ → Option (Bool × σ)) (start n : Nat) (s : σ) :
    rangeValue (fun i t => (step i t).map fun (v, post) =>
      (if v then .normal else .yielded false, post)) (fun _ => some true) start n s =
      (all step start n s).map fun (ok, post) => (.yielded ok, post) := by
  induction n generalizing start s with
  | zero => rfl
  | succ n ih =>
    rw [rangeValue, all]
    cases step start s with
    | none => rfl
    | some pair =>
      obtain ⟨v, post⟩ := pair
      cases v with
      | false => rfl
      | true => exact ih (start+1) post

mutual
/-- Mutations to enclosing variables survive exiting a local scope. -/
def run (M : Runtime A) {Γ : L.Scope} : Query A Γ → M.Env Γ → Option (M.Value L.truth × M.Env Γ)
  | .term x, env => do return (← x.eval M.toMeaning env, env)
  | .call op, env => M.act op env
  | .matchesGuard g, env => do return (M.boolean (← g.eval M.toMeaning env).isSome, env)
  | .andGuard g right, env => do
    let some locals ← g.eval M.toMeaning env | return (M.boolean false, env)
    let (v, post) ← right.run M (prepend locals env)
    return (v, dropBindings _ post)
  | .andThen x right, env => do
    if M.test (← x.eval M.toMeaning env) then right.run M env else return (M.boolean false, env)
  | .casesOf x arms, env => do
    select M arms (← x.eval M.toMeaning env) env
  | .every _ lo hi op, env => do
    let start := M.bound (← lo.eval M.toMeaning env)
    let stop := M.bound (← hi.eval M.toMeaning env)
    let (yes, post) ← all (fun i s => do
      let (answer, _, next) ← M.act op (M.index i, s)
      return (M.test answer, next)) start (stop - start) env
    return (M.boolean yes, post)

/-- A successful pattern commits to its arm, even when evaluation fails. -/
def select (M : Runtime A) {Γ : L.Scope} {k : L.Kind} :
    QueryArms A Γ k → M.Value k → M.Env Γ → Option (M.Value L.truth × M.Env Γ)
  | .nil, _, _ => none
  | .cons p body more, x, env => do
    match M.select p x with
    | none => select M more x env
    | some locals =>
      let (v, post) ← body.run M (prepend locals env)
      return (v, dropBindings _ post)
end

/-- Add value-producing Boolean expressions alongside existing operations.
The other operations retain their original type and evaluation. -/
inductive Op (A : Actions L) : L.Scope → Option L.Kind → Type where
  /-- A primitive of the original language. -/
  | base {Γ k} (x : A.Op Γ k) : Op A Γ k
  /-- A composite expression used as a single initializer or return value. -/
  | ask {Γ} (q : Query A Γ) : Op A Γ (some L.truth)

/-- Query syntax erases directly into the enclosing expression. -/
abbrev actions (A : Actions L) : Actions L where
  Element := A.Element
  Optional := A.Optional
  Op := Op A
  erase := fun
    | .base x => A.erase x
    | .ask q => q.erase

/-- Parameters are updated in place in the enclosing scope. -/
abbrev runtime (M : Runtime A) : Runtime (actions A) where
  toMeaning := M.toMeaning
  items := M.items
  payload := M.payload
  act := fun
    | .base x, env => M.act x env
    | .ask q, env => q.run M env

end Query
end Blood.Prove.Source.Typed.Control
