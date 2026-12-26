import Blood.Compiler.Infer.Unify.Code

namespace Blood.Compiler.Infer.Unify.Source
open Prove.Source (Environment Ref)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Fallible Transfer dropBindings)
open Occurs (State)

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- The four unmodified parameters after the receiver and type table
are preserved even on the early exits. -/
def env (s : State) (g : Goal) : Environment Value args :=
  (s, g.nodes, g.sigs, g.left, g.right, g.rel, ())

/-- The close and rollback imports operate on the child's final table. -/
def finish (lib : Library) (m : Mark) (out : Result) : Option Response := do
  let t ← match out.answer with
    | .ok () => lib.close out.state.arena.table
    | .error _ => lib.rollback out.state.arena.table m
  return (out.answer, replace out.state t)

/-- Separate the effects of marking, recursive comparison, and cleanup.
This reduction does not assume anything about any of the four imports. -/
def run (lib : Library) (s : State) (g : Goal) : Option Response := do
  if g.left = g.right then return (.ok (), s)
  let (m, t) ← lib.mark s.arena.table
  let out ← lib.go (replace s t) .fresh g
  finish lib m out

private def flag : Except UnifyErr Unit → Transfer UnifyErr Unit
  | .ok () => .value ()
  | .error e => .failed e

/-- Each catch arm obtains its own payload and then rethrows. In
particular it cannot reach either another arm or a second close. -/
theorem caught (lib : Library) (s : State) (g : Goal) (m : Mark) (cache : Memo) (e : UnifyErr) :
    Fallible.runArms (runtime lib) 0 handlers e (m, cache, env s g) =
      (lib.rollback s.arena.table m).map fun t =>
        (.failed e, m, cache, env (replace s t) g) := by
  cases e <;> cases h : lib.rollback s.arena.table m <;>
    simp [handlers, restorePair, Fallible.runArms, Fallible.run, select, prepend, env, make,
      Fallible.pop, Fallible.proceed, dropBindings, runtime, meaning, act, read, dest,
      Prove.Source.resolve, Ref.get, Ref.set, Prove.Source.Typed.Term.eval,
      Prove.Source.Typed.Actuals.eval, h]

theorem guarded_exact (lib : Library) (s : State) (g : Goal) (m : Mark) (out : Result)
    (call : lib.go s .fresh g = some out) :
    guarded.run (runtime lib) 0 (m, Memo.fresh, env s g) =
      (finish lib m out).map fun x => (flag x.1, m, out.memo, env x.2 g) := by
  obtain ⟨answer, after, used⟩ := out
  have invokeGo : (runtime lib).act (.go dest (read "types") (read "sigs") seen
      (read "left") (read "right") (read "rel"))
      (Γ := locals) (m, Memo.fresh, env s g) = some (answer, m, used, env after g) := by
    cases g
    simp [runtime, act, env, read, dest, seen, Prove.Source.resolve, Ref.get, Ref.set,
      Prove.Source.Typed.Term.eval, call]
  rw [guarded, Fallible.run, Fallible.run, Fallible.run, invokeGo]
  cases answer with
  | error e =>
    change Fallible.proceed (Fallible.runArms (runtime lib) 0 handlers e (m, used, env after g)) _ = _
    rw [caught]
    cases h : lib.rollback after.arena.table m <;> simp [Fallible.proceed, finish, flag, h]
  | ok u =>
    cases h : lib.close after.arena.table <;>
      simp [Fallible.proceed, Fallible.run, finish, flag, runtime, meaning, act, env, dest,
        Prove.Source.resolve, Ref.get, Ref.set, h]

private theorem entered (lib : Library) (s : State) (g : Goal) (ne : g.left ≠ g.right) :
    code.run (runtime lib) 0 (env s g) = do
      let (m, t) ← lib.mark s.arena.table
      let (flow, _, _, rest) ← guarded.run (runtime lib) 0 (m, Memo.fresh, env (replace s t) g)
      return (flow, rest) := by
  cases opened : lib.mark s.arena.table with
  | none =>
    simp [code, Fallible.run, Fallible.proceed, runtime, meaning, env, read, dest,
      Prove.Source.resolve, Ref.get, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval,
      make, act, ne, opened, Fallible.pop]
  | some pair =>
    obtain ⟨m, t⟩ := pair
    cases ran : guarded.run (runtime lib) 0 (m, Memo.fresh, env (replace s t) g) <;>
      simp only [runtime, meaning, env] at ran <;>
      simp [code, Fallible.run, Fallible.proceed, Fallible.pop, dropBindings, runtime, meaning,
        env, read, dest, Prove.Source.resolve, Ref.get, Ref.set, Prove.Source.Typed.Term.eval,
        Prove.Source.Typed.Actuals.eval, make, act, ne, opened, ran]

/-- Exact execution for every combination of imports, including a failed
interpretation at the call, in the cleanup, or before entering the body. -/
theorem execute (lib : Library) (s : State) (g : Goal) :
    code.exec (runtime lib) 0 (env s g) =
      (run lib s g).map fun x => (x.1, env x.2 g) := by
  by_cases equal : g.left = g.right
  · simp [run, code, Fallible.exec, Fallible.run, env, runtime, meaning, read, Prove.Source.resolve,
      Ref.get, Prove.Source.Typed.Term.eval, equal]
  rw [Fallible.exec, entered lib s g equal]
  simp only [run, equal, ↓reduceIte]
  cases lib.mark s.arena.table with
  | none => rfl
  | some pair =>
    obtain ⟨m, t⟩ := pair
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases call : lib.go (replace s t) .fresh g with
    | none =>
      cases g
      simp [guarded, Fallible.run, Fallible.proceed, runtime, meaning, act, env,
        read, dest, seen, Prove.Source.resolve, Ref.get, Prove.Source.Typed.Term.eval, call]
    | some out =>
      rw [guarded_exact _ _ _ _ _ call, Option.bind_some]
      cases finish lib m out with
      | none => rfl
      | some pair =>
        obtain ⟨answer, _⟩ := pair
        cases answer <;> rfl

end Blood.Compiler.Infer.Unify.Source
