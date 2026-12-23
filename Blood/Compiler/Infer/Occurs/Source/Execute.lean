import Blood.Compiler.Infer.Occurs.Source.Dispatch

namespace Blood.Compiler.Infer.Occurs.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Routine Exit thenDo unbind dropBindings inject
  repeatMatch repeatIndex resume)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {lib : Library}

variable {nodes : List Ty} {s : State} {v : Var}

/-- The two initial helper calls are linked in the same order as the
source. All subsequent compression writes survive the enclosing scopes. -/
theorem execute (linked : Implements lib) (valid : Ready nodes s.arena)
    (room : Room nodes s.arena) (ok : s.scratch.Valid)
    (inside : v.index < s.arena.table.rows.slots.length) (t : TypeId) :
    occurs.runMut (runtime lib) (fuel nodes) (s, nodes, v, t, ()) =
      (s.occurs nodes v t).map fun out => (out.1, out.2, nodes, v, t, ()) := by
  let a := s.arena
  let b := (a.lookup v).2
  let c := (b.resolve nodes t).2
  let f : Frame := ⟨nodes, v, t, (a.lookup v).1, (b.resolve nodes t).1⟩
  have ab := valid.lookup_equiv inside
  have ac := ab.trans ((valid.equivalent ab).resolve_equiv t)
  have hops := (room.after ab).hops
  have run := dispatch_exact linked f ⟨c, s.scratch⟩ (valid.equivalent ac) (room.after ac) ok
  simp only [runtime, meaning, Frame.head, Frame.inputs, f, a, b, c, Arena.lookup] at run
  have look := linked.resolve (s.arena.lookup v).2 nodes t hops
  simp only [Arena.lookup] at look
  simp [occurs, Routine.runMut, Stmt.run, act, find, Prove.Source.Typed.Term.eval,
    runtime, meaning, ref, read, resolve, Ref.get, Ref.set, unbind, unary, linked.find,
    look, State.occurs, Arena.lookup, run, Function.comp_def]
  generalize State.dispatch _ _ _ _ = result
  cases result <;> rfl

end Blood.Compiler.Infer.Occurs.Source
