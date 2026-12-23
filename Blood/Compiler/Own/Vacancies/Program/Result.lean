import Blood.Compiler.Own.Vacancies.Program.Append

namespace Blood.Compiler.Own.Vacancies.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed.Control (Stmt Routine inject thenDo unbind resume forList forRange Exit)
open Signature.Vector (appendOne)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {lib : Imports}

/-- A caller marks its first reaching edge independently of its source.
Even a nonempty destination on that edge has well-defined execution. -/
def Frame.next (f : Frame) (xs : List Row) :=
  if f.initial then merge xs f.src else Vacancies.join xs f.src

theorem join_exact (ok : Comparisons lib) (f : Frame) (xs : List Row)
    (room : xs.length + f.src.length < 2^64) :
    join.runMut (runtime lib) 0 (f.args xs) =
      some (decide (f.next xs ≠ xs), f.args (f.next xs)) := by
  rw [Routine.runMut, join]
  simp [Stmt.run, Prove.Source.Typed.Term.eval, read, ref, resolve, Ref.get, runtime,
    meaning, literal, Frame.args, unary, binary, rows, Frame.next]
  by_cases h : f.initial = true
  · simp only [ite_eq_left h]
    erw [run_first ok f xs room]
    rfl
  · simp only [ite_eq_right h, thenDo, Option.bind_eq_bind, Option.bind_some, Frame.read]
    erw [run_passes ok f xs room]
    rfl

/-- An ordinary repeated visit returns the exact change to a single
entry row. It cannot report progress merely from reordering a source. -/
theorem join_reached (ok : Comparisons lib) (before after : List (List Row))
    (xs ys : List Row) (room : xs.length + ys.length < 2^64) :
    join.runMut (runtime lib) 0 (before ++ xs :: after, before.length, ys, false, ()) =
      some (decide (Vacancies.join xs ys ≠ xs),
        before ++ Vacancies.join xs ys :: after, before.length, ys, false, ()) :=
  join_exact ok ⟨before, after, ys, false⟩ xs room

/-- A fresh block receives the entire unique source vector. The worklist
must still record a newly reached block when its first row is empty. -/
theorem join_first (ok : Comparisons lib) (before after : List (List Row)) (ys : List Row)
    (unique : Unique ys) (room : ys.length < 2^64) :
    join.runMut (runtime lib) 0 (before ++ [] :: after, before.length, ys, true, ()) =
      some (decide (ys ≠ []), before ++ ys :: after, before.length, ys, true, ()) := by
  have start : merge [] ys = ys := first_exact unique
  have initial := join_exact ok ⟨before, after, ys, true⟩ [] (by simpa using room)
  simpa [Frame.args, Frame.next, Frame.blocks, start] using initial

/-- The change flag is a complete test of inclusion at any reached block
whose rows agree on the certainty bits. -/
theorem no_change (ok : Comparisons lib) (before after : List (List Row))
    (xs ys : List Row) (room : xs.length + ys.length < 2^64) (valid : Uniform xs) :
    join.run (runtime lib) 0 (before ++ xs :: after, before.length, ys, false, ()) =
      some false ↔ Covers xs ys := by
  rw [← Routine.runMut_result, join_reached ok before after xs ys room]
  simp [stable_iff valid]

end Blood.Compiler.Own.Vacancies.Program
