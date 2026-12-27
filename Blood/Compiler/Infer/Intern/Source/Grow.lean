import Blood.Compiler.Infer.Intern.Source.Double
import Blood.Compiler.Infer.Intern.Source.Fill

namespace Blood.Compiler.Infer.Intern.Source.Grow
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Stmt Routine Outcome Exit unbind repeatWhile resume thenDo forRange)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

variable {lib : Library} {i n count cap : Nat} {ns : List Ty} {bs : Buckets} {f g : Frame}
  {ix out : Storage} {pass : Pass}

/-- During replay, the old bucket vector remains installed in the
receiver. Only the fresh local vector changes. -/
def env (ix : Storage) (n cap : Nat) (f : Frame) : Environment Value locals :=
  (f.buckets, frame f.nodes { ix with hashes := f.hashes } n cap)

theorem step (valid : Places lib) (ix : Storage) (n cap fuel : Nat)
    {current : Frame} (fits : i < 2^32) (capacity : Capacity f.buckets.length)
    (start : Pass.rebuild.prepare f i = some current) (ran : current.placeAt ⟨i⟩ = some bs) :
    unbind (insert.run (runtime lib) fuel (i, env ix n cap f)) =
      some (.normal, env ix n cap { current with buckets := bs }) := by
  cases start
  have installed := valid fits capacity ran
  simp [insert, env, frame, Stmt.run, runtime, act, Prove.Source.Typed.Term.eval, meaning,
    read, ref, Prove.Source.resolve, Ref.get, Target.get, Target.set, Ref.set, installed, unbind]

/-- The range bound is the number of cached hashes, even with more
rows in the input vector. -/
theorem install (valid : Places lib) (fuel : Nat) (count : ix.hashes.length ≤ 2^32)
    (capacity : Capacity cap)
    (ran : fill .rebuild 0 ix.hashes.length ⟨ns, ix.hashes, List.replicate cap none⟩ = some f) :
    rebuild.run (runtime lib) fuel (frame ns ix n cap) =
      some (.normal, frame ns { ix with buckets := f.buckets } n cap) := by
  have resized := range (env ix n cap)
    (fun j s => unbind (insert.run (runtime lib) fuel (j, s)))
    (pass := .rebuild) (step valid ix n cap fuel) (by simpa) (by simpa) ran
  obtain ⟨nsEq, hsEq, _⟩ := rebuild_columns ran
  simp [rebuild, Stmt.run, runtime, meaning, Prove.Source.Typed.Term.eval, frame, read, ref,
    Prove.Source.resolve, Ref.get, loop, args]
  erw [resized]
  simp only [env, frame, nsEq, hsEq]
  rfl

theorem exec (valid : Places lib) (fits : n ≤ 2^32) (count : ix.hashes.length ≤ 2^32)
    (ran : grow ns ix n = some out) :
    code.exec (runtime lib) 29 (ns, ix, n, ()) = some (ns, out, n, ()) := by
  obtain ⟨cap, chosen, proof⟩ := capacity fits
  simp only [grow, chosen, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
  obtain ⟨f, fill, rfl⟩ := ran
  have resized := run lib ns ix 29 fits (by decide) chosen
  have filled := install (n := n) valid 29 count proof.toCapacity fill
  rw [code, Routine.exec]
  simp only [Stmt.run, Prove.Source.Typed.Term.eval, runtime, meaning, Option.bind_eq_bind,
    Option.bind_some]
  erw [resized]
  simp only [thenDo, Option.bind_eq_bind, Option.bind_some]
  erw [filled]
  rfl

end Blood.Compiler.Infer.Intern.Source.Grow

namespace Blood.Compiler.Infer.Intern.Source

/-- A grow is permitted up to the count after allocating the last
legal ordinal. The physical cache may still lag that count. -/
def Grows (lib : Library) : Prop :=
  ∀ {ns : List Ty} {ix out : Storage} {n : Nat},
    n ≤ 2^32 → ix.hashes.length ≤ 2^32 → grow ns ix n = some out → lib.grow ns ix n = some out

end Blood.Compiler.Infer.Intern.Source
