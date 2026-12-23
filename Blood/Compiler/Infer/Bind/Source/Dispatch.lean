import Blood.Compiler.Infer.Bind.Source.Write

namespace Blood.Compiler.Infer.Solver
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning prepend)
open Prove.Source.Typed.Control (Actions Runtime Output Stmt Fallible Transfer dropBindings)
open Occurs (State)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {lib : Library} {s : State} {f : Frame} {t : TypeId} {v : Var}

/-- A missing type fails before the first indexed read. The error's
left-hand side uses the original name or ordinal zero. -/
theorem missing_exact (lib : Library) (s : State) (outside : f.nodes.length ≤ f.target.index) :
    Ran lib f s dispatch (.error (.mismatch (s.arena.name f.root) f.target), s) := by
  refine ⟨.failed (.mismatch (s.arena.name f.root) f.target), ?_, rfl⟩
  by_cases valid : f.root.index < s.arena.tys.length <;>
    simp [dispatch, missing, Fallible.run, runtime, meaning, Frame.env, read, resolve, Ref.get, unary,
      binary, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, make, outside,
      Fallible.proceed, Fallible.pop, dropBindings, Arena.name, valid]

/-- Enter the variable branch, propagating an error or leaving on
success. The subsequent occurrence test is never evaluated. -/
theorem merge_exact (linked : Implements lib) (ok : Valid f.nodes s)
    (inside : f.root.index < s.arena.table.rows.slots.length)
    (hit : f.nodes[f.target.index]? = some (.infer v.index)) :
    Ran lib f s dispatch (s.liftArena (s.arena.unionVars f.root v)) := by
  have call := linked.union ok.space (Rule.safe_lookups ok.ready ok.ranked inside (ok.ready.variables hit))
  have small := (List.getElem?_eq_some_iff.mp hit).choose
  unfold Ran
  generalize s.arena.unionVars f.root v = out at call ⊢
  obtain ⟨result, post⟩ := out
  refine ⟨match result with | .ok _ => .leave | .error e => .failed e, ?_, by cases result <;> rfl⟩
  cases result <;>
    simp [dispatch, missing, merge, Fallible.run, Stmt.run, runtime, meaning, Frame.env, read,
      dest, resolve, Ref.get, Ref.set, act, unary, binary, Prove.Source.Typed.Term.eval,
      Nat.not_le.mpr small, hit, select, variableOf, prepend, call, Fallible.proceed, Fallible.pop,
      dropBindings, State.liftArena]

/-- A concrete head does not bind a local variable and continues
without any effect from the two preceding guards. -/
theorem concrete_exact (lib : Library) {row : Ty} (hit : f.nodes[f.target.index]? = some row)
    (plain : variableOf row = none) {out : Response} (run : Ran lib f s (.seq check write) out) :
    Ran lib f s dispatch out := by
  obtain ⟨flag, ran, done⟩ := run
  have small := (List.getElem?_eq_some_iff.mp hit).choose
  refine ⟨flag, ?_, done⟩
  rw [dispatch, Fallible.run]
  have safe : missing.run (runtime lib) 0 (f.env s) = some (.value (), f.env s) := by
    simp [missing, Fallible.run, runtime, meaning, Frame.env, read, resolve, Ref.get,
      Prove.Source.Typed.Term.eval, unary, binary, Nat.not_le.mpr small]
  have skip : merge.run (runtime lib) 0 (f.env s) = some (.value (), f.env s) := by
    simp [merge, Fallible.run, runtime, meaning, Frame.env, read, resolve, Ref.get,
      Prove.Source.Typed.Term.eval, unary, binary, hit, select, plain]
  rw [safe]
  change (Fallible.seq merge (.seq check write)).run (runtime lib) 0 (f.env s) = _
  rw [Fallible.run, skip]
  exact ran

/-- All cases of dispatch are total on a valid table. The target need
not be canonical or in range for this source correspondence. -/
theorem dispatch_exact (linked : Implements lib) (ok : Valid f.nodes s)
    (inside : f.root.index < s.arena.table.rows.slots.length) :
    ∃ out, s.bindHead f.nodes f.root f.target = some out ∧ Ran lib f s dispatch out := by
  rw [State.bindHead]
  cases hit : f.nodes[f.target.index]? with
  | none => exact ⟨_, rfl, missing_exact lib s (List.getElem?_eq_none_iff.mp hit)⟩
  | some row =>
    dsimp only
    cases var : variableOf row with
    | some v =>
      obtain rfl := variableOf_iff.mp var
      exact ⟨_, rfl, merge_exact linked ok inside hit⟩
    | none =>
      obtain ⟨found, post, ran, answer, _⟩ := Occurs.correct ok.ready ok.stamps inside f.target
      change s.occurs f.nodes f.root f.target = some (found, post) at ran
      rw [ran]
      exact ⟨_, rfl, concrete_exact lib hit var
        (check_exact linked ok inside ran (Rule.space_after ok.space answer.same.toPreserved))⟩

end Blood.Compiler.Infer.Solver
