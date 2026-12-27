import Blood.Compiler.Infer.Unify.Step.Operation

namespace Blood.Compiler.Infer.Unify.Step
open Occurs (State)
open Prove.Source.Typed (prepend)
open Unify.Source (read)
open Prove.Source.Typed.Control (Fallible Guard)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

variable (lib : Library) (f : Frame) (s : State) (m : Memo) (a b : Ty)

/-- Project a single pattern local after either normal or exceptional exit. -/
theorem project_local {Γ : Source.Scope} {name : String} {k : Source.Kind}
    (pull : Env Γ → Env args)
    (run : Prove.Source.Typed.Control.Execution (runtime lib) .error ((name, k) :: Γ) none) :
    observe pull (Fallible.pop (L := Source.language) (A := actions) (M := runtime lib)
      (err := Source.Kind.error) (Γ := Γ) (k := none) [(name, k)] run) =
      observe (Γ := (name, k) :: Γ) (fun post => pull post.2) run := by
  cases run <;> rfl

/-- A question mark transfers an error only after installing the result
of the call. The proof is uniform over one or two mutable receivers. -/
theorem propagation {Γ : Source.Scope} {α : Type} (pull : Env Γ → Env args)
    (localEnv : Env Γ) (op : Effect Γ (some .outcome))
    (call : Option α) (expose : α → Result) (save : α → Env Γ)
    (effect : (runtime lib).act op localEnv = (do
      let x ← call
      return ((expose x).answer, save x)))
    (state : ∀ x, (pull (save x)).1 = (expose x).state)
    (memo : ∀ x, (pull (save x)).2.2.2.1 = (expose x).memo) :
    observe pull (Fallible.run (runtime lib) 0 (.propagate .reason op) localEnv) =
      call.map expose := by
  rw [Fallible.run, effect]
  cases call with
  | none => rfl
  | some x =>
    have hs := state x
    have hm := memo x
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    generalize expose x = value at hs hm ⊢
    obtain ⟨result, post, next⟩ := value
    cases result <;> simp only [observe, Option.map_some, answer, hs, hm]

theorem expected_eval :
    expectedView.eval (runtime lib).toMeaning (f.loaded s m a b) =
      some ((peel f.goal.rel a).map (·, ())) := by
  obtain ⟨⟨ns, sigs, x, y, rel⟩, pair⟩ := f
  cases rel <;> first | rfl | cases a <;> rfl

theorem supplied_eval :
    suppliedView.eval (runtime lib).toMeaning (f.loaded s m a b) =
      some ((peel f.goal.rel b).map (·, ())) := by
  obtain ⟨⟨ns, sigs, x, y, rel⟩, pair⟩ := f
  cases rel <;> first | rfl | cases b <;> rfl

theorem peel_read {rel : Types.Rel} {t : Ty} {id : TypeId} (yes : peel rel t = some id) :
    rel = .read := by
  unfold peel at yes
  split at yes
  · assumption
  · contradiction

/-- The guard for the inner view is evaluated with elem already bound. -/
theorem inner_eval (u : TypeId) :
    Guard.eval (runtime lib).toMeaning (Γ := ("elem", Source.Kind.ty) :: rows)
      (u, f.loaded s m a b) (.matchTag (read "nb") (.element .view "inner")) =
      some ((view b).map (·, ())) := by cases b <;> rfl

theorem supplied_variable :
    Guard.eval (runtime lib).toMeaning (f.loaded s m a b)
      (.matchTag (read "nb") (.variable "vb")) = some ((variableOf b).map (·, ())) := rfl

theorem views_run : observe fromRows (views.run (runtime lib) 0 (f.loaded s m a b)) =
    operation lib f.goal s m (onViews f.goal a b) := by
  rw [views, Fallible.run, expected_eval, onViews]
  cases left : peel f.goal.rel a with
  | some u =>
    dsimp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, prepend]
    rw [project_local, borrow, Fallible.run, inner_eval]
    cases inner : view b with
    | some v =>
      dsimp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, prepend, operation]
      rw [project_local, ← peel_read left]
      exact (propagation lib _ _ _ _ id
        (fun x : Result => (v, u, f.loaded x.state x.memo a b)) rfl (fun _ => rfl)
        (fun _ => rfl)).trans (congrFun Option.map_id _)
    | none =>
      dsimp only [Option.map_none, Option.bind_eq_bind, Option.bind_some, operation]
      exact (propagation lib _ _ _ _ id
        (fun x : Result => (u, f.loaded x.state x.memo a b)) rfl (fun _ => rfl)
        (fun _ => rfl)).trans (congrFun Option.map_id _)
  | none =>
    dsimp only [Option.map_none, Option.bind_eq_bind, Option.bind_some]
    rw [Fallible.run, supplied_variable]
    cases var : variableOf b with
    | some w =>
      dsimp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, prepend, operation]
      rw [project_local]
      exact propagation lib _ _ _ _ (reuse m) (fun x => (w, f.loaded x.2 m a b)) rfl
        (fun _ => rfl) (fun _ => rfl)
    | none =>
      dsimp only [Option.map_none, Option.bind_eq_bind, Option.bind_some]
      rw [Fallible.run, supplied_eval]
      cases right : peel f.goal.rel b with
      | none => exact policy_run lib f s m a b
      | some u =>
        dsimp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, prepend, operation]
        rw [project_local, ← peel_read right]
        exact (propagation lib _ _ _ _ id
          (fun x : Result => (u, f.loaded x.state x.memo a b)) rfl (fun _ => rfl)
          (fun _ => rfl)).trans (congrFun Option.map_id _)

end Blood.Compiler.Infer.Unify.Step
