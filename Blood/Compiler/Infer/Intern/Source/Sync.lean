import Blood.Compiler.Infer.Intern.Source.Reserve
import Blood.Compiler.Infer.Intern.Source.Backfill

namespace Blood.Compiler.Infer.Intern.Source.Sync
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Stmt Routine Outcome Exit unbind repeatWhile resume thenDo forRange)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

variable {lib : Library} {i n count cap : Nat} {ns : List Ty} {bs : Buckets} {f g : Frame}
  {ix out : Storage} {pass : Pass}
variable {mode : Mode}

/-- After reset, both early returns preserve the possibly cleared state. -/
def remaining (hash : Hash) (ns : List Ty) (ix : Storage) : Option (Mode × Storage) := do
  if ix.buckets.length = 0 ∧ ns.length < linearLimit then return (.scan, ix)
  if ix.indexed = ns.length then return (.hashed, ix)
  let current ← allocate ns ix
  return (.hashed, ← backfill hash ns current)

theorem split_sync (hash : Hash) (ns : List Ty) (ix : Storage) :
    sync hash ns ix = remaining hash ns (clean ns.length ix) := by
  simp only [sync, remaining, allocate, clean]
  repeat' first | rfl | split

theorem scan_test (lib : Library) (ns : List Ty) (ix : Storage) :
    (Prove.Source.Typed.Term.both vacant (.two .lt (read "n") (.lit .limit))).eval
      (meaning lib) (ns.length, ns, ix, ()) =
        some (decide (ix.buckets.length = 0 ∧ ns.length < linearLimit)) := by
  by_cases zero : ix.buckets.length = 0 <;>
    simp [vacant, bucketCount, Prove.Source.Typed.Term.eval, read, ref, Prove.Source.resolve,
      Ref.get, meaning, zero]

theorem synchronize (grow : Grows lib) (place : Places lib) (fuel : Nat)
    (fits : ns.length ≤ 2^32) (ok : Bounds ns.length ix)
    (ran : remaining lib.hash ns ix = some (mode, out)) :
    chooseMode.run (runtime lib) fuel (ns.length, ns, ix, ()) =
      some (.returned (decide (mode = .hashed)), ns.length, ns, out, ()) := by
  rw [chooseMode, Stmt.run, scan_test]
  unfold remaining at ran
  split at ran
  · rename_i scan
    cases ran
    simp only [scan]
    rfl
  · rename_i large
    simp only [decide_eq_false large, Option.bind_eq_bind, Option.bind_some,
      runtime, meaning, id_eq, Bool.false_eq_true, ↓reduceIte, Stmt.run]
    have eq : ((.two .eq (.one .indexed (read "ix")) (read "n") : Term locals .bool)).eval
        (meaning lib) (ns.length, ns, ix, ()) = some (decide (ix.indexed = ns.length)) := rfl
    erw [eq]
    split at ran
    · rename_i same
      cases ran
      simp only [same]
      rfl
    · rename_i different
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at ran
      obtain ⟨base, alloc, after, fill, rfl, rfl⟩ := ran
      obtain ⟨start, cap⟩ := allocated fits ok alloc
      simp only [decide_eq_false different, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
      erw [reserved grow fuel fits ok alloc]
      simp only [thenDo, Option.bind_eq_bind, Option.bind_some]
      erw [backfilled place fuel fits start cap fill]
      rfl

/-- The modeled mode and the entire updated receiver are observable
together, including updates that precede an early return. -/
theorem run (grow : Grows lib) (place : Places lib) (fuel : Nat)
    (fits : ns.length ≤ 2^32) (ok : Attached lib.hash ns ix)
    (ran : sync lib.hash ns ix = some (mode, out)) :
    code.runMut (runtime lib) fuel (ns, ix, ()) =
      some (decide (mode = .hashed), ns, out, ()) := by
  have post := synchronize grow place fuel fits (bounds ok) (mode := mode) (out := out)
    ((split_sync lib.hash ns ix).symm.trans ran)
  simp only [code, Routine.runMut, Stmt.run, Prove.Source.Typed.Term.eval, runtime, meaning, read,
    ref, Prove.Source.resolve, Ref.get, args, Option.bind_eq_bind, Option.bind_some,
    ↓reduceDIte, Option.get_some]
  erw [clear lib fuel ns ix]
  simp only [thenDo, Option.bind_eq_bind, Option.bind_some]
  erw [post]
  rfl

/-- Contract for the synchronization import after decoding the mode. -/
def Linked (lib : Library) : Prop :=
  ∀ {ns : List Ty} {ix : Storage} {result : Mode × Storage},
    ns.length ≤ 2^32 → Attached lib.hash ns ix →
    sync lib.hash ns ix = some result → lib.sync ns ix = some result

end Blood.Compiler.Infer.Intern.Source.Sync
