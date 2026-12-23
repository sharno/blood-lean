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

variable {lib : Calls}

/-- Leaf classification is exact on all five variants. -/
theorem run_isRef (h : Handle) :
    isRef.run (runtime lib) 0 (h, ()) = some (Test.reference.accept h) := by
  cases h <;> rfl

theorem run_handle (d : Domains) (i : Id) :
    pathHandle.run (runtime lib) 0 (d, i, ()) = some (d.handle i) := by
  by_cases inside : i.index < d.handles.length <;>
    simp [pathHandle, procedure, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval,
      read, ref, resolve, Ref.get, runtime, meaning, unary, binary, literal, Raw.Source.unary,
      Raw.Source.binary, inject, unbind, Domains.handle, inside]

/-- The two imports used by the parent walks. -/
structure Classifies (lib : Calls) : Prop where
  /-- Match the three reference variants. -/
  isRef : ∀ h, lib .isRef (h, ()) = some (Test.reference.accept h)
  /-- Consult the handle column. -/
  handle : ∀ d i, lib .pathHandle (d, i, ()) = some (Domains.handle d i)

/-- Each successful guard drops the matched value after the body.
An early return leaves the cursor on the matched ancestor. -/
def iterationBody (lib : Calls) (t : Test) (fuel : Nat) (v : Id × Unit)
    (s : Environment Value parentScope) : Outcome (Environment Value parentScope) Bool :=
  unbind ((visit t).run (runtime lib) fuel (v.1, s))

theorem run_visit (ok : Classifies lib) (t : Test) (fuel : Nat)
    (v : Id) (d : Domains) (i : Id) :
    iterationBody lib t fuel (v, ()) (some v, d, i, ()) =
      if t.accept (d.handle v) then some (.returned true, some v, d, i, ())
      else (d.parent v).map fun nextId => (.normal, nextId, d, i, ()) := by
  cases t <;>
    simp [iterationBody, visit, accepts, parent, pathAt, Stmt.run, Prove.Source.Typed.Term.eval,
      Prove.Source.Typed.Actuals.eval, read, ref, resolve, Ref.get, Ref.set, runtime, meaning,
      unary, binary, literal, Raw.Source.unary, Raw.Source.binary, inject, ok.handle, ok.isRef,
      unbind, Domains.parent]
  all_goals
    cases kind : d.handle v <;> cases row : d.tree.paths[v.index]? <;> rfl

/-- Successful iteration patterns are exactly the present cursors. -/
def guardParent (s : Environment Value parentScope) : Option (Option (Id × Unit)) :=
  some (s.1.map fun i => (i, ()))

/-- Execute the actual guard and body of the loop. -/
def scan (lib : Calls) (t : Test) (fuel : Nat) (n : Nat) :=
  repeatMatch guardParent (iterationBody lib t fuel) n

/-- Interpret normal completion as the trailing false and a return
as its exact value. -/
def answer (run : Outcome (Environment Value parentScope) Bool) : Option Bool := do
  match ← run with
  | (.normal, _) => return false
  | (.returned b, _) => return b
  | (.skip, _) | (.stop, _) | (.yielded _, _) | (.recur _, _) => none

theorem scan_eq (ok : Classifies lib) (t : Test) (d : Domains)
    (i : Id) (fuel n : Nat) (atId : Option Id) :
    answer (scan lib t fuel n (atId, d, i, ())) = climb d t n atId := by
  induction n generalizing atId with
  | zero => cases atId <;> rfl
  | succ n ih =>
    cases atId with
    | none => rfl
    | some v =>
      change answer (resume (iterationBody lib t fuel (v, ()) (some v, d, i, ()))
        (scan lib t fuel n)) = _
      rw [run_visit ok, climb]
      cases h : t.accept (d.handle v) with
      | true => rfl
      | false =>
        cases next : d.parent v with
        | none => rfl
        | some j => exact ih j

theorem while_eq (t : Test) (fuel : Nat) (s : Environment Value parentScope) :
    (Stmt.whileMatch (A := actions) (read "at") (.present t) (visit t)).run (runtime lib) fuel s =
      scan lib t fuel fuel s := by
  have guardEq : (fun env : Environment Value parentScope =>
      ((read (k := .raw .optional) "at" : Term parentScope _).eval (meaning lib) env).map
        (select (.present t))) = guardParent := by
    funext env
    obtain ⟨val, rest⟩ := env
    cases val <;> rfl
  rw [Stmt.run]
  erw [guardEq]
  rfl

/-- The initialized query exactly matches the physical upward walk
even on malformed columns, where a bad table read can fail. -/
theorem run_ancestors (ok : Classifies lib) (t : Test) (d : Domains) (i : Id) :
    (ancestors t).run (runtime lib) d.tree.paths.length (d, i, ()) = Flow.behind d t i := by
  have initial : (parent (read "d") (read "path") : Term pathArgs _).eval (meaning lib) (d, i, ()) =
      d.parent i := by
    simp [parent, pathAt, Prove.Source.Typed.Term.eval, read, ref, resolve, Ref.get, meaning,
      unary, binary, Raw.Source.unary, Raw.Source.binary, Domains.parent]
    cases d.tree.paths[i.index]? <;> rfl
  rw [Routine.run, ancestors.eq_def, Stmt.run, Flow.behind]
  erw [initial]
  cases h : d.parent i with
  | none => rfl
  | some first =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [Stmt.run, while_eq]
    rw [← scan_eq ok t d i d.tree.paths.length d.tree.paths.length first]
    cases scan lib t d.tree.paths.length d.tree.paths.length (first, d, i, ()) with
    | none => rfl
    | some pair => obtain ⟨flag, env⟩ := pair; cases flag <;> rfl

end Blood.Compiler.Own.Flow.Program
