import Blood.Compiler.Infer.Unify.Probe.Dispatch

namespace Blood.Compiler.Infer.Unify.Probe
open Occurs (State)
open Unify.Step (Env)
open Unify.Source (Scope read dest seen)
open Prove.Source.Typed.Control (Query Stmt Routine Exit unbind)

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- Projecting a statement to its actual returned Boolean preserves
the caller variables and the effects of any completed local actions. -/
def returned {Γ : Scope} (frame : State → Memo → Env Γ) (out : Option Answer) :
    Option (Exit Bool × Env Γ) :=
  out.map fun (yes, s, m) => (.returned yes, frame s m)

/-- Check the cache before comparing. Remember the pair only after
success, retaining a failed child's private memo without the pair. -/
def cached (lib : Library) (f : Frame) (a b : Ty) (use : Bool) (s : State) (m : Memo) :
    Option Answer := do
  if use && decide (f.pair ∈ m.solved) then return (true, s, m)
  let (same, post, next) ← perform lib f.goal f.below s m (choose f.goal.sigs a b)
  return (same, post, if use && same then next.remember f.pair else next)

variable (lib : Library) (f : Frame) (a b : Ty) (use : Bool) (s : State) (m : Memo)

theorem compare_eq :
    compare.run (Query.runtime (runtime lib)) 0 (f.charged a b use s m) =
      returned (f.charged a b use) (cached lib f a b use s m) := by
  have hit : Prove.Source.Typed.Term.eval (L := Source.language) (Γ := cache)
      (runtime lib).toMeaning (.both (read "memoize") (.two .known (read "seen") (read "pair")))
      (f.charged a b use s m) = some (use && decide (f.pair ∈ m.solved)) := by cases use <;> rfl
  have check : (Query.runtime (runtime lib)).act (Γ := cache)
      (.ask (.casesOf (read "na") arms)) (f.charged a b use s m) =
      encode (f.charged a b use) (perform lib f.goal f.below s m (choose f.goal.sigs a b)) :=
    dispatch_eq lib f use s m a b
  rw [compare, Stmt.run, cached]
  erw [hit]
  simp only [Option.bind_eq_bind, Option.bind_some, id_eq]
  split
  · rfl
  rw [Stmt.run, check]
  cases perform lib f.goal f.below s m (choose f.goal.sigs a b) with
  | none => rfl
  | some out =>
    obtain ⟨same, post, next⟩ := out
    cases use <;> cases same <;> rfl

/-- Wildcard acceptance precedes both the allowance charge and cache lookup. -/
def loaded (lib : Library) (f : Frame) (a b : Ty) (s : State) (m : Memo) : Option Answer := do
  if Hint.wildcard a || Hint.wildcard b then return (true, s, m)
  let (use, next) ← lib.spend m
  cached lib f a b use s next

private theorem wildcard :
    Prove.Source.Typed.Term.eval (runtime lib).toMeaning
      (.either (.either (.either (.isTag (read "na") .never) (.isTag (read "nb") .never))
        (.isTag (read "na") .inferTag)) (.isTag (read "nb") .inferTag))
      (f.loaded a b s m) = some (Hint.wildcard a || Hint.wildcard b) := by
  simp [Prove.Source.Typed.Term.eval, runtime, Source.meaning, Source.select, Source.read,
    Prove.Source.resolve, Prove.Source.Ref.get, Frame.loaded, Hint.wildcard]
  by_cases left : a = .never <;> by_cases right : b = .never <;> simp [left, right]
  cases variableOf a <;> cases variableOf b <;> rfl

theorem inspect_eq :
    inspect.run (Query.runtime (runtime lib)) 0 (f.loaded a b s m) =
      returned (f.loaded a b) (loaded lib f a b s m) := by
  have call : (Query.runtime (runtime lib)).act
      (Γ := ("pair", Source.Kind.pair) :: rows) (.base (.spend seen))
      (f.pair, f.loaded a b s m) = (do
    let (use, next) ← lib.spend m
    return (use, f.pair, f.loaded a b s next)) := rfl
  rw [inspect, Stmt.run, loaded]
  erw [wildcard lib f a b s m]
  simp only [Option.bind_eq_bind, Option.bind_some, id_eq]
  split
  · rfl
  rw [Stmt.run]
  change unbind (Stmt.run (Query.runtime (runtime lib)) 0
    (Γ := ("pair", Source.Kind.pair) :: rows)
    (.effect "memoize" .infer (.base (.spend seen)) compare) (f.pair, f.loaded a b s m)) = _
  rw [Stmt.run, call]
  cases lib.spend m with
  | none => rfl
  | some pair =>
    obtain ⟨charged, next⟩ := pair
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    erw [compare_eq lib f a b charged s next]
    cases cached lib f a b charged s next <;> rfl

end Blood.Compiler.Infer.Unify.Probe
