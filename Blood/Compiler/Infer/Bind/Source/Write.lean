import Blood.Compiler.Infer.Bind.Source.Contract

namespace Blood.Compiler.Infer.Solver
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning prepend)
open Prove.Source.Typed.Control (Actions Runtime Output Stmt Fallible Transfer dropBindings)
open Occurs (State)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {lib : Library} {s : State} {f : Frame} {t : TypeId} {v : Var}

/-- Either short column suffices to exit before a physical lookup. -/
theorem short (lib : Library) (f : Frame) (s : State)
    (missing : s.arena.table.rows.read f.root.index = none) :
    write.run (runtime lib) 0 (f.env s) = some (.leave, f.env s) := by
  by_cases slots : f.root.index < s.arena.table.rows.slots.length
  · have out : s.arena.table.rows.ranks.length ≤ f.root.index := by
      apply Nat.le_of_not_gt
      intro ok
      simp [Rows.read, slots, ok] at missing
    simp [write, Fallible.run, Frame.env, read, resolve, Ref.get, Prove.Source.Typed.Term.eval,
      runtime, meaning, unary, binary, Nat.not_le.mpr slots, out]
  · simp [write, Fallible.run, Frame.env, read, resolve, Ref.get, Prove.Source.Typed.Term.eval,
      runtime, meaning, unary, binary, Nat.le_of_not_gt slots]

/-- The source first checks each column separately, then calls the
writer. A single undo slot suffices under a checkpoint. -/
theorem write_exact (linked : Implements lib) (f : Frame) (s : State) (room : Rule.Space s.arena) :
    Ran lib f s write (s.finish f.root f.target false) := by
  cases hit : s.arena.table.rows.read f.root.index with
  | none =>
    refine ⟨.leave, ?_, rfl⟩
    simpa [State.finish, Arena.install_missing hit] using short lib f s hit
  | some prior =>
    obtain ⟨left, right⟩ := Rows.bounds hit
    have saved := linked.setSlot hit (.bound f.target) (fun h => by have := room h; omega)
    refine ⟨.value (), ?_, rfl⟩
    rw [Table.setSlot_eq hit] at saved
    simp [write, Fallible.run, Frame.env, read, resolve, Ref.get, Ref.set, dest, act,
      Prove.Source.Typed.Term.eval, runtime, meaning, unary, binary, make, Prove.Source.Typed.Actuals.eval,
      Nat.not_le.mpr left,
      Nat.not_le.mpr right, State.finish, Arena.install_eq hit, saved]

/-- A successful or unsuccessful search determines the next statement
only after its updates become visible in the caller. -/
theorem check_exact (linked : Implements lib) (ok : Valid f.nodes s)
    (inside : f.root.index < s.arena.table.rows.slots.length) {found : Bool} {post : State}
    (run : s.occurs f.nodes f.root f.target = some (found, post)) (room : Rule.Space post.arena) :
    Ran lib f s (.seq check write) (post.finish f.root f.target found) := by
  have call := (linked.occurs ok.ready ok.room ok.stamps inside f.target).trans run
  cases found with
  | true =>
    refine ⟨.failed (.cycle f.root f.target), ?_, rfl⟩
    simp [Fallible.run, check, runtime, meaning, Prove.Source.Typed.Term.eval, Frame.env, read, dest,
      resolve, Ref.get, Ref.set, act, call, Fallible.proceed, State.finish]
    rfl
  | false =>
    obtain ⟨flag, ran, done⟩ := write_exact linked f post room
    refine ⟨flag, ?_, done⟩
    simp only [Frame.env, runtime, meaning] at ran
    simp [Fallible.run, check, runtime, meaning, Prove.Source.Typed.Term.eval, Frame.env, read, dest,
      resolve, Ref.get, Ref.set, act, call, Fallible.proceed, ran]

end Blood.Compiler.Infer.Solver
