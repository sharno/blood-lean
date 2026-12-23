import Blood.Prove.Blocks.Simulate
import Blood.Prove.Blocks.Finish

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

namespace Between
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable (ops : Ops) (budget : Nat) (g : Query) (tag : UInt32) (s : Scratch)

/-- After both pop locals leave scope, the surviving state agrees with
the concrete vector update followed by its scan. -/
theorem iteration_eq :
    iteration.run ops budget (outer g tag s) = (g.pop tag s).map (outer g tag) := by
  dsimp [iteration, Effect.run, Term.eval, read, localRef, resolve, Ref.get, Ref.set, Field.read,
    Field.write, Option.get, outer, inputs, Option.bind_eq_bind, Option.bind_some]
  simp only [Option.bind_assoc, Option.bind_some]
  simp only [Query.pop, Option.bind_eq_bind, Option.map_bind, Function.comp_def]
  iterate 3 (congr 1; funext)
  rename_i _ cur _
  let after := {s with stack := s.stack.take (s.stack.length - 1)}
  change ((explore.run ops budget (inner g tag cur (s.stack.length - 1) after)).bind
    fun e => some e.2.2) = (g.scan tag cur after).map (outer g tag)
  rw [explore_eq]
  cases g.scan tag cur after <;> rfl

theorem nonempty_eq : nonempty.eval (outer g tag s) = Query.pending s := rfl

theorem loop_eq (fuel : Nat) :
    iterateWhile (fun e => nonempty.eval e) (iteration.run ops budget) fuel (outer g tag s) =
      (g.loop tag fuel s).map (outer g tag) :=
  loop_lift (outer g tag) Query.pending (fun e => nonempty.eval e) (g.pop tag)
    (iteration.run ops budget) (nonempty_eq g tag) (iteration_eq ops budget g tag) fuel s

theorem cleared_eq :
    clearAndScan.run ops budget (outer g tag s) =
      (g.start tag budget s.stamps).map fun t => (tag, outer g tag t) := by
  let cleared := Scratch.mk s.stamps [] []
  change (if decide (g.target ≥ g.count) then some (tag, outer g tag cleared) else
    ((seed.run ops budget (outer g tag cleared)).bind fun env =>
      (iterateWhile (fun e => nonempty.eval e) (iteration.run ops budget) budget env).bind
        fun e => some (e.1, e))) = _
  simp only [Query.start, Option.bind_eq_bind, decide_eq_true_eq]
  split
  · rfl
  · rw [seed_eq]
    cases g.scan tag g.target cleared with
    | none => rfl
    | some mid =>
      simp only [Option.map_some, Option.bind_some]
      rw [loop_eq]
      cases g.loop tag budget mid <;> rfl

/-- Agreement also for malformed buffers or insufficient fuel. The
proof of successful execution with valid inputs is separate. -/
theorem run_eq :
    program.run ops budget (inputs g s) =
      (g.run ops budget s).map fun ans => (ans.1, inputs g ans.2) := by
  let pair := ops.reserve s.stamps g.count
  let init := { s with stamps := pair.2 }
  change ((clearAndScan.run ops budget (outer g pair.1 init)).bind fun ans =>
    some (ans.1, ans.2.2)) = _
  rw [cleared_eq]
  change ((g.start pair.1 budget pair.2).map _).bind _ =
    ((g.start pair.1 budget pair.2).bind fun t => some (pair.1, t)).map _
  cases g.start pair.1 budget pair.2 <;> rfl

end Between

end Blood.Prove.Blocks
