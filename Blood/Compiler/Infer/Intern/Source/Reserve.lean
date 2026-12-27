import Blood.Compiler.Infer.Intern.Source.SyncCode
import Blood.Compiler.Infer.Intern.Source.Grow

namespace Blood.Compiler.Infer.Intern.Source.Sync
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Stmt Routine Outcome Exit unbind repeatWhile resume thenDo forRange)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

variable {lib : Library} {i n count cap : Nat} {ns : List Ty} {bs : Buckets} {f g : Frame}
  {ix out : Storage} {pass : Pass}

/-- Only the following size facts are required for machine execution. -/
structure Bounds (n : Nat) (ix : Storage) : Prop where
  /-- The suffix starts within the node vector. -/
  start : ix.indexed ≤ n
  /-- The cache can be rehashed by ordinal. -/
  cached : ix.hashes.length ≤ n
  /-- The sevenfold load calculation fits. -/
  limit : ix.buckets.length ≤ 2^33
  /-- Allocated buckets support masked probing. -/
  allocated : ix.buckets.length ≠ 0 → Capacity ix.buckets.length

/-- Reset all three fields on a shrink, before any early return. -/
def clean (n : Nat) (ix : Storage) : Storage := if ix.indexed > n then empty else ix

theorem bounds {hash : Hash} (ok : Attached hash ns ix) : Bounds ns.length (clean ns.length ix) := by
  have init (n : Nat) : Bounds n empty := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by simp [empty]⟩
  cases ok with
  | empty => simpa [clean, empty] using init ns.length
  | @cached nodes bs ready more =>
    have unchanged : ¬ nodes.length > (nodes ++ more).length := by simp
    simp only [clean, storage, unchanged, ↓reduceIte]
    exact ⟨by simp, by simp, ready.bounded, fun _ => ready.capacity⟩
  | shrunk shorter => rw [clean, ite_eq_left shorter]; exact init _

/-- The conditional call preserves all columns other than buckets. -/
def allocate (ns : List Ty) (ix : Storage) : Option Storage :=
  if ix.buckets.length = 0 ∨ ns.length * 10 > ix.buckets.length * 7 then grow ns ix ns.length
  else some ix

theorem allocated (fits : ns.length ≤ 2^32) (ok : Bounds ns.length ix)
    (ran : allocate ns ix = some out) : out.indexed ≤ ns.length ∧ Capacity out.buckets.length := by
  rw [allocate] at ran
  split at ran
  · obtain ⟨cap, chosen, proof⟩ := capacity fits
    simp only [grow, chosen, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
    obtain ⟨f, fill, rfl⟩ := ran
    have size := (rebuild_columns fill).2.2
    simp only [List.length_replicate] at size
    exact ⟨ok.start, size.symm ▸ proof.toCapacity⟩
  · rename_i enough
    cases ran
    exact ⟨ok.start, ok.allocated (fun h => enough (.inl h))⟩

theorem clear (lib : Library) (fuel : Nat) (ns : List Ty) (ix : Storage) :
    reset.run (runtime lib) fuel (ns.length, ns, ix, ()) =
      some (.normal, ns.length, ns, clean ns.length ix, ()) := by
  by_cases short : ix.indexed > ns.length <;>
    simp [reset, Stmt.run, runtime, meaning, Prove.Source.Typed.Term.eval, read, ref,
      Prove.Source.resolve, Ref.get, Ref.set, act, thenDo, short, clean, empty]

theorem needed (lib : Library) (fits : ns.length ≤ 2^32) (ok : Bounds ns.length ix) :
    need.eval (meaning lib) (ns.length, ns, ix, ()) =
      some (decide (ix.buckets.length = 0 ∨ ns.length * 10 > ix.buckets.length * 7)) := by
  have test : (overloaded (read "n") (bucketCount (read "ix")) : Term locals .bool).eval
      (meaning lib) (ns.length, ns, ix, ()) = some (decide (ns.length * 10 > ix.buckets.length * 7)) :=
    load rfl rfl fits ok.limit
  rw [need, Prove.Source.Typed.Term.eval, test]
  by_cases zero : ix.buckets.length = 0 <;>
    simp [vacant, bucketCount, Prove.Source.Typed.Term.eval, read, ref, Prove.Source.resolve,
      Ref.get, meaning, zero]

theorem reserved (valid : Grows lib) (fuel : Nat) (fits : ns.length ≤ 2^32)
    (ok : Bounds ns.length ix) (ran : allocate ns ix = some out) :
    reserve.run (runtime lib) fuel (ns.length, ns, ix, ()) = some (.normal, ns.length, ns, out, ()) := by
  rw [reserve, Stmt.run, needed lib fits ok]
  unfold allocate at ran
  split at ran
  · rename_i yes
    have grew := valid fits (Nat.le_trans ok.cached fits) ran
    simp only [yes, decide_true, Option.bind_eq_bind, Option.bind_some]
    simp [Stmt.run, runtime, meaning, act, read, ref, Prove.Source.resolve,
      Prove.Source.Typed.Term.eval, Ref.get, Ref.set, grew]
  · rename_i no
    cases ran
    simp only [decide_eq_false no]
    rfl

end Blood.Compiler.Infer.Intern.Source.Sync
