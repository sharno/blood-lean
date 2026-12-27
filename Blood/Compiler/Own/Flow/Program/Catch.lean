import Blood.Compiler.Own.Flow.Deepest
import Blood.Compiler.Own.Flow.Program.Exact

namespace Blood.Compiler.Own.Flow.Program
open Overlap (Key)
open Raw (State)
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Routine Output Outcome)
open Surface (Expr)
open Prove.Source.Typed.Control (forRange repeatMatch resume unbind thenDo inject)
open Prove.Source.Typed (prepend)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {d : Domains} {cur : Id} {xs rest : List Key} {x : Key} {i : Nat}
  {a : Intern.PathKey} {p : Raw.Path}

/-- Cursor, base id, steps and start position after the let binding. -/
abbrev catching : Scope := ("at", .raw .pathId) :: suffixArgs

/-- Drop the range index but preserve both kinds of loop control. -/
def tryChild (lib : Calls) (i : Nat) (env : Environment Value catching) :
    Outcome (Environment Value catching) CollapsedPath :=
  unbind (catchStep.run (runtime lib) 0 (i, env))

theorem catch_one (lib : Calls) (base : Id) (start : Nat) (step : xs[i]? = some x)
    (found : d.tree.paths[cur.index]? = some p) :
    tryChild lib i (cur, d, base, xs, start, ()) =
    some (if x == Step.element && p.element then (.skip, cur, d, base, xs, start, ())
      else match d.tree.children ⟨cur, x⟩ with
        | none => (.returned (.prefixOnly cur), cur, d, base, xs, start, ())
        | some child => (.normal, child, d, base, xs, start, ())) := by
  cases edge : d.tree.children ⟨cur, x⟩ <;> cases x <;>
    simp [tryChild, catchStep, childExpr, pathAt, Stmt.run, thenDo, Prove.Source.Typed.Term.eval,
      read, ref, resolve, Ref.get, Ref.set, runtime, meaning, unary, binary, select, Raw.Source.select,
      Raw.Source.unary, Raw.Source.binary, step, found, unwrap, unbind, inject, Step.element, edge]
  all_goals
    cases p.element <;> simp [edge]

theorem has_element (good : d.tree.Accurate) (found : d.tree.paths[cur.index]? = some p)
    (eq : Intern.key p.addr = a) : p.element = a.steps.contains Step.element := by
  subst a
  exact (good _ (List.mem_of_getElem? found)).1

/-- Only the first missing child can return a prefix. Skipping a repeated
element never changes a successful traversal into a partial one. -/
def status (tree : State) (cur : Id) (steps : List Key) : Exit CollapsedPath :=
  if (follow tree cur steps).isSome then .normal else .returned (.prefixOnly (deepest tree cur steps))

theorem catch_range (lib : Calls) (ok : Ready d.tree) (good : d.tree.Accurate)
    (base : Id) (start : Nat) (hit : Intern.atId d.tree.pool.cells cur = some a)
    (remaining : xs.drop i = rest) :
    forRange (tryChild lib) i rest.length (cur, d, base, xs, start, ()) =
      some (status d.tree cur (collapse (a.steps.contains Step.element) rest),
        deepest d.tree cur (collapse (a.steps.contains Step.element) rest),
        d, base, xs, start, ()) := by
  induction rest generalizing i cur a with
  | nil => rfl
  | cons x rest ih =>
    have head : xs[i]? = some x := by rw [← List.head?_drop, remaining]; rfl
    have tail : xs.drop (i+1) = rest := by rw [← List.tail_drop, remaining]; rfl
    obtain ⟨p, found, eq⟩ := physical hit
    rw [List.length_cons, forRange, catch_one lib _ _ head found,
      has_element good found eq, collapse]
    split
    · exact ih hit tail
    · rw [status, deepest, follow, List.foldlM_cons]
      cases step : d.tree.children ⟨cur, x⟩ with
      | none => rfl
      | some j =>
        have suffix := ih ((ok.child hit x).mp step) tail
        have agreed : (a.child x).steps.contains Step.element =
            (a.steps.contains Step.element || x == Step.element) := by
          apply Bool.eq_iff_iff.mpr
          simp [Intern.PathKey.child]
          grind
        rw [agreed] at suffix
        exact suffix

/-- Starting beyond the end is permitted and does not read the vector.
The bound on the loop comes from the captured end, independent of fuel. -/
theorem run_collapse (lib : Calls) (ok : Ready d.tree) (good : d.tree.Accurate)
    (hit : Intern.atId d.tree.pool.cells cur = some a) (xs : List Key) (start : Nat) :
    let steps := collapse (a.steps.contains Step.element) (xs.drop start)
    let dest := deepest d.tree cur steps
    collapseFrom.run (runtime lib) 0 (d, cur, xs, start, ()) =
      some (if (follow d.tree cur steps).isSome then .exact dest else .prefixOnly dest) := by
  intro steps dest
  have run := catch_range lib ok good cur start hit (xs := xs) (i := start) rfl
  rw [List.length_drop] at run
  simp only [Routine.run, collapseFrom, procedure, Stmt.run, Prove.Source.Typed.Term.eval, read, ref,
    resolve, runtime, meaning, unary, Raw.Source.unary, Option.bind_eq_bind, Option.bind_some]
  erw [run]
  unfold status
  split <;> rfl

/-- The wrapper discards the completion flag without changing the chosen path. -/
theorem run_catch (lib : Calls) (d : Domains) (cur : Id) (xs : List Key) (start : Nat)
    (result : CollapsedPath) (linked : lib .collapseFrom (d, cur, xs, start, ()) = some result) :
    extendCatch.run (runtime lib) 0 (d, cur, xs, start, ()) = some result.path := by
  simp only [Routine.run, extendCatch, Stmt.run, Prove.Source.Typed.Term.eval,
    Prove.Source.Typed.Actuals.eval, read, ref, runtime, meaning,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  erw [linked]
  rfl

end Blood.Compiler.Own.Flow.Program
