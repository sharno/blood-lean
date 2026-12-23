import Blood.Compiler.Infer.Occurs.Source.Iteration
import Blood.Compiler.Infer.Occurs.Correct

namespace Blood.Compiler.Infer.Occurs.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Routine Exit thenDo unbind dropBindings inject
  repeatMatch repeatIndex resume)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {lib : Library}

/-- The loop parameter is local to one iteration. -/
def body (lib : Library) (n : Nat) (i : Nat) (env : Environment Value loopArgs) :
    Option (Exit Bool × Environment Value loopArgs) :=
  unbind (iteration.run (runtime lib) n (i, env))

/-- Translate the functional answer into a procedure return, with
updated outer locals, after consuming the final break. -/
def returned (f : Frame) (out : Bool × State) : Exit Bool × Environment Value loopArgs :=
  (.returned out.1, f.loop out.2)

variable {f : Frame} {a : Arena} {s : State} {i : Nat}

/-- End-to-end simulation of the indexed loop. The outer iteration
budget decreases, but each child loop receives the full original bound. -/
theorem scan_exact (linked : Implements lib) (valid : Ready f.nodes a) (room : Room f.nodes a)
    (n : Nat) (enough : (f.graph a).capacity ≤ n) (budget : Nat) (same : Equivalent a s.arena)
    (q : Queue (f.graph a) f.first i s.scratch) :
    repeatIndex (body lib n) budget i (f.loop s) =
      (State.scan f.nodes f.needle budget i s).map (returned f) := by
  induction budget generalizing i s with
  | zero => rfl
  | succ budget ih =>
    rw [repeatIndex, State.scan]
    by_cases done : i = s.scratch.work.length
    · subst i
      have last := iteration_done lib n f s
      simp [body, unbind, Frame.entry, last, returned] at *
    have inside : i < s.scratch.work.length := by have := q.cursor; omega
    have safe : i+1 < 2^64 := by
      have capacity := q.bounded
      rw [Graph.capacity_eq] at capacity
      exact Nat.lt_of_le_of_lt (Nat.le_trans inside capacity) room.queue
    have current := List.getElem?_eq_getElem inside
    have real := iteration_exact linked n f s i _ current (room.after same).hops q.large safe
      (fits valid room same q enough _)
    have stepOk := Occurs.step valid same q current
    change Progress (f.graph a) f.first i (s.step f.nodes f.needle s.scratch.work[i]) at stepOk
    have ran : body lib n i (f.loop s) =
        some (next i (s.step f.nodes f.needle s.scratch.work[i]).1,
          f.loop (s.step f.nodes f.needle s.scratch.work[i]).2) := by
      change unbind (iteration.run (runtime lib) n (f.entry s i)) = _
      rw [real]
      rfl
    rw [ran, ite_eq_right done]
    simp only [current, Option.bind_eq_bind, Option.bind_some]
    cases action : s.step f.nodes f.needle s.scratch.work[i] with
    | mk signal post =>
      rw [action] at stepOk
      cases signal with
      | found => rfl
      | advance => exact ih stepOk.1 stepOk.2

/-- The same fixed budget covers all inner loops and the final test. -/
theorem run_index (linked : Implements lib) (valid : Ready f.nodes a) (room : Room f.nodes a)
    {scratch : Scratch} (ok : scratch.Valid) :
    let post := State.mk a (scratch.start f.nodes.length f.first)
    repeatIndex (body lib (fuel f.nodes)) (fuel f.nodes) 0 (f.loop post) =
      (State.scan f.nodes f.needle (fuel f.nodes) 0 post).map (returned f) := by
  dsimp only
  apply scan_exact linked valid room _ _ _ (Equivalent.refl a) (Queue.beginWalk ok _ _)
  rw [Graph.capacity_eq]
  change 1 + edges f.nodes ≤ 2 + edges f.nodes
  omega

end Blood.Compiler.Infer.Occurs.Source
