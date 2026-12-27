import Blood.Compiler.Infer.Intern.Source.SyncCode
import Blood.Compiler.Infer.Intern.Source.Fill

namespace Blood.Compiler.Infer.Intern.Source.Sync
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Stmt Routine Outcome Exit unbind repeatWhile resume thenDo forRange)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

variable {lib : Library} {i n count cap : Nat} {ns : List Ty} {bs : Buckets} {f g : Frame}
  {ix out : Storage} {pass : Pass}

/-- The indexed counter remains at the start of the range until the
last placement returns. -/
def env (n start : Nat) (f : Frame) : Environment Value locals :=
  (n, f.nodes, ⟨f.hashes, f.buckets, start⟩, ())

theorem step (valid : Places lib) (n start fuel : Nat)
    {current : Frame} (fits : i < 2^32) (capacity : Capacity f.buckets.length)
    (prep : (Pass.backfill lib.hash).prepare f i = some current)
    (ran : current.placeAt ⟨i⟩ = some bs) :
    unbind (insert.run (runtime lib) fuel (i, env n start f)) =
      some (.normal, env n start { current with buckets := bs }) := by
  simp only [Pass.prepare, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at prep
  obtain ⟨row, hit, rfl⟩ := prep
  have placed := valid (f := { f with hashes := f.hashes ++ [lib.hash row] }) fits capacity ran
  simp [insert, env, Stmt.run, runtime, act, Prove.Source.Typed.Term.eval, meaning,
    read, ref, Prove.Source.resolve, Ref.get, Target.get, Target.set, Ref.set, placed, unbind,
    thenDo, hit]

theorem same_nodes (ran : fill (.backfill lib.hash) i n f = some g) : g.nodes = f.nodes := by
  induction n generalizing i f with
  | zero => cases ran; rfl
  | succ n ih =>
    simp only [fill, Pass.prepare, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ran
    obtain ⟨_, ⟨_, _, rfl⟩, _, _, rest⟩ := ran
    have eq := ih rest
    exact eq

/-- Every iteration updates the interner under the old count.
The final assignment publishes all the new hashes together. -/
theorem backfilled (valid : Places lib) (fuel : Nat) (fits : ns.length ≤ 2^32)
    (start : ix.indexed ≤ ns.length) (cap : Capacity ix.buckets.length)
    (ran : backfill lib.hash ns ix = some out) :
    extend.run (runtime lib) fuel (ns.length, ns, ix, ()) =
      some (.returned true, ns.length, ns, out, ()) := by
  simp only [backfill, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
  obtain ⟨f, filled, rfl⟩ := ran
  have post := range (env ns.length ix.indexed)
    (fun j s => unbind (insert.run (runtime lib) fuel (j, s)))
    (pass := .backfill lib.hash) (step valid ns.length ix.indexed fuel) (by omega) cap filled
  simp [extend, Stmt.run, runtime, meaning, Prove.Source.Typed.Term.eval, read, ref,
    Prove.Source.resolve, Ref.get, locals, args]
  erw [post]
  simp only [env, same_nodes filled]
  rfl

end Blood.Compiler.Infer.Intern.Source.Sync
