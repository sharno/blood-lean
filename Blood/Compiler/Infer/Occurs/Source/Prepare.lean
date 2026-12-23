import Blood.Compiler.Infer.Occurs.Source.Scan

namespace Blood.Compiler.Infer.Occurs.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Routine Exit thenDo unbind dropBindings inject
  repeatMatch repeatIndex resume)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {lib : Library}

/-- Execute the field assignment, truncation and first push. Their
combined observable result is a one-element work vector. -/
theorem seed_exact (lib : Library) (f : Frame) (s : State) (gen : UInt32) (n : Nat) :
    seed.run (runtime lib) n (gen, f.nodes.length, f.head s) =
      repeatIndex (body lib n) n 0 (f.loop {s with scratch.gen := gen, scratch.work := [f.first]}) := by
  simp [seed, Stmt.run, Prove.Source.Typed.Term.eval, runtime, meaning, thenDo, act, ref, read, resolve,
    Ref.get, Ref.set, Frame.loop, Frame.head, Frame.inputs]
  rfl

/-- Fully grown state, before checking for generation wraparound. -/
def grown (f : Frame) (s : State) : State :=
  { s with scratch.seen := Scratch.grow s.scratch.seen f.nodes.length }

theorem reset_exact (lib : Library) (f : Frame) (s : State) (n : Nat) :
    reset.run (runtime lib) n (s.scratch.gen + 1, f.nodes.length, f.head (grown f s)) =
      repeatIndex (body lib n) n 0 (f.loop ⟨s.arena, s.scratch.start f.nodes.length f.first⟩) := by
  by_cases wrap : s.scratch.gen + 1 = 0
  · have seeded := seed_exact lib f
      { grown f s with scratch.seen := List.replicate (grown f s).scratch.seen.length 0 } 1 n
    simp only [runtime, meaning, Frame.loop, Frame.head, Frame.inputs, grown] at seeded
    simp [reset, Stmt.run, Prove.Source.Typed.Term.eval, runtime, meaning, binary, thenDo, act,
      List.map_const', ref, read, resolve, Ref.get, Ref.set, Frame.loop, Frame.head, Frame.inputs, grown,
      Scratch.start, wrap, seeded]
  · have seeded := seed_exact lib f (grown f s) (s.scratch.gen + 1) n
    simp only [runtime, meaning, Frame.loop, Frame.head, Frame.inputs, grown] at seeded
    simp [reset, Stmt.run, Prove.Source.Typed.Term.eval, runtime, meaning, binary, thenDo, read,
      resolve, Ref.get, Frame.loop, Frame.head, Frame.inputs, grown, Scratch.start, wrap, seeded]

theorem prepare_exact (linked : Implements lib) (f : Frame) (s : State) (valid : Ready f.nodes s.arena)
    (room : Room f.nodes s.arena) (ok : s.scratch.Valid) :
    prepare.run (runtime lib) (fuel f.nodes) (f.head s) =
      (State.scan f.nodes f.needle (fuel f.nodes) 0
        ⟨s.arena, s.scratch.start f.nodes.length f.first⟩).map (fun out => (.returned out.1, f.head out.2)) := by
  have done := (reset_exact lib f s (fuel f.nodes)).trans (run_index linked valid room ok)
  simp only [runtime, meaning, Frame.head, Frame.inputs, grown, Scratch.grow] at done
  simp [prepare, Stmt.run, Prove.Source.Typed.Term.eval, runtime, meaning, unary, binary, thenDo, unbind,
    act, read, ref, resolve, Ref.get, Ref.set, Frame.head, Frame.inputs, done, Function.comp_def,
    returned, Frame.loop]

end Blood.Compiler.Infer.Occurs.Source
