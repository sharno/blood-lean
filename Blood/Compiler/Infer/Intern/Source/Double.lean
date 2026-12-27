import Blood.Compiler.Infer.Intern.Source.Resize

namespace Blood.Compiler.Infer.Intern.Source.Grow
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Stmt Routine Outcome Exit unbind repeatWhile resume thenDo forRange)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

variable {lib : Library} {i n count cap : Nat} {ns : List Ty} {bs : Buckets} {f g : Frame}
  {ix out : Storage} {pass : Pass}

/-- Before allocating the new vector. -/
def frame (ns : List Ty) (ix : Storage) (n cap : Nat) : Environment Value loop := (cap, ns, ix, n, ())

theorem decide_load (lib : Library) (ns : List Ty) (ix : Storage)
    (fits : n ≤ 2^32) (limit : cap ≤ 2^33) :
    test.eval (meaning lib) (frame ns ix n cap) = some (decide (n * 10 > cap * 7)) :=
  load rfl rfl fits limit

theorem twice (lib : Library) (ns : List Ty) (ix : Storage) (n fuel : Nat)
    (limit : cap ≤ 2^33) :
    double.run (runtime lib) fuel (frame ns ix n cap) = some (.normal, frame ns ix n (cap*2)) := by
  have inc : word (cap*2) = some (cap*2) := ite_eq_left (by omega)
  simp [double, Stmt.run, runtime, meaning, read, ref, Prove.Source.resolve,
    Prove.Source.Typed.Term.eval, frame, Ref.get, Ref.set, inc]

/-- The interpreter budget counts successful doublings. The final
condition is evaluated even when the remaining budget is zero. -/
theorem run (lib : Library) (ns : List Ty) (ix : Storage) (fuel : Nat)
    {budget target : Nat} (fits : n ≤ 2^32) (limit : cap * 2^budget ≤ 2^33)
    (chosen : choose n budget cap = some target) :
    repeatWhile (fun s => (test.eval (meaning lib) s).map id) (double.run (runtime lib) fuel)
      budget (frame ns ix n cap) = some (.normal, frame ns ix n target) := by
  have bound := Nat.le_trans (Nat.le_mul_of_pos_right cap (Nat.two_pow_pos budget)) limit
  induction budget generalizing cap with
  | zero =>
    rw [choose] at chosen
    split at chosen
    · contradiction
    · rename_i done
      cases chosen
      simp [repeatWhile, decide_load lib ns ix fits bound, done]
  | succ budget ih =>
    rw [choose] at chosen
    rw [repeatWhile, decide_load lib ns ix fits bound]
    split at chosen
    · rename_i needs
      have next : cap * 2 * 2^budget ≤ 2^33 := by
        rw [Nat.mul_right_comm, Nat.mul_assoc, ← Nat.pow_succ]
        exact limit
      simp only [needs, decide_true, Option.map_some, id_eq, Option.bind_eq_bind,
        Option.bind_some, ↓reduceIte, twice lib ns ix n fuel bound]
      exact ih next chosen (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos budget)) next)
    · rename_i done
      cases chosen
      simp [done]

end Blood.Compiler.Infer.Intern.Source.Grow
