import Blood.Compiler.Infer.Occurs.Source.Prepare

namespace Blood.Compiler.Infer.Occurs.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Routine Exit thenDo unbind dropBindings inject
  repeatMatch repeatIndex resume)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {lib : Library}

theorem dispatch_exact (linked : Implements lib) (f : Frame) (s : State)
    (valid : Ready f.nodes s.arena) (room : Room f.nodes s.arena) (ok : s.scratch.Valid) :
    dispatch.run (runtime lib) (fuel f.nodes) (f.head s) =
      (s.dispatch f.nodes f.needle f.first).map fun out => (.returned out.1, f.head out.2) := by
  have start := prepare_exact linked f s valid room ok
  simp only [runtime, meaning, Frame.head, Frame.inputs] at start
  by_cases good : f.first.index < f.nodes.length
  · have hit := List.getElem?_eq_getElem good
    simp [dispatch, Stmt.run, Prove.Source.Typed.Term.eval, runtime, meaning, unary, binary,
      read, ref, resolve, Ref.get, Frame.head, Frame.inputs, Nat.not_le.mpr good, hit,
      select, State.dispatch, linked.child]
    cases var : variableOf f.nodes[f.first.index] with
    | some v =>
      simp [act, find, Prove.Source.Typed.Term.eval, Ref.get, Ref.set, prepend, dropBindings,
        linked.find, inject, Arena.lookup]
      rfl
    | none =>
      cases kids : f.nodes[f.first.index].children with
      | nil => rfl
      | cons x xs => exact start
  · have outside := Nat.le_of_not_gt good
    rw [dispatch, Stmt.run, State.dispatch, List.getElem?_eq_none outside]
    simp [Prove.Source.Typed.Term.eval, runtime, meaning, unary, binary, read, resolve, Ref.get,
      Frame.head, Frame.inputs, outside, inject]

end Blood.Compiler.Infer.Occurs.Source
