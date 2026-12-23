import Blood.Compiler.Signature.Note.Collect

namespace Blood.Compiler.Signature.Note
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)
open Signature.Vector (Env Proc Slot slot runtime Imports Sorter actions Supply mutate
  appendOne exchange vacant exchange_boundary read_boundary)
open Prove.Source.Typed.Control (unbind thenDo forRange resume)

variable {eq : Equality} {lib : Calls} {sorter : Sorter} {imports : Imports}
    {d : Regions} {m : Mode} {p : ParamPath}

variable {before gap tail saved ps mid out : List ParamPath} {j : Nat} {x old : ParamPath}

/-- The two index sums are checked before use. The write sees the
post-replacement vector, so the temporary is consumed exactly once. -/
theorem move_tail_step (src : d.stop + j < 2^64) (dst : destination d m p + j < 2^64)
    (get : exchange ps (d.stop+j) vacant = some (x, mid))
    (put : exchange mid (destination d m p+j) x = some (old, out)) :
    runIndex eq lib sorter imports d.size moveTail j (moving d m p saved ps) =
      some (.normal, moving d m p saved out) := by
  simp [runIndex, moveTail, carry, Stmt.run, Prove.Source.Typed.Term.eval, Code.read,
    slot, Slot.get, Slot.set, resolve, Ref.get, Ref.set, runtime, meaning, Code.binary,
    mutate, Supply.run, moving, buffer, counting, finding, atPosition, inputs,
    src, dst, get, put, unbind]

/-- A nonempty gap separates each destination from the unread suffix.
Advancing the cursors slides this gap one place to the right. -/
theorem shift_range (cap : Fits d) (dst : before.length = destination d m p + j)
    (src : (before ++ gap).length = d.stop + j)
    (size : (before ++ gap ++ tail).length = d.size) (nonempty : 0 < gap.length) :
    ∃ leftover : List ParamPath, leftover.length = gap.length ∧
      forRange (runIndex eq lib sorter imports d.size moveTail) j tail.length
        (moving d m p saved (before ++ gap ++ tail)) =
        some (.normal, moving d m p saved (before ++ tail ++ leftover)) := by
  induction tail generalizing j before gap with
  | nil => exact ⟨gap, rfl, by simp [forRange]⟩
  | cons x tail ih =>
    cases gap with
    | nil => contradiction
    | cons old rest =>
      have readAt := exchange_boundary (before ++ old :: rest) tail x vacant
      rw [src] at readAt
      have writeAt := exchange_boundary before (rest ++ vacant :: tail) old x
      rw [dst] at writeAt
      have fits : d.stop + j < 2^64 := by
        unfold Fits at cap
        rw [List.length_append, src, List.length_cons] at size
        omega
      have targets : destination d m p + j < 2^64 := by
        rw [List.length_append] at src
        omega
      have move := move_tail_step (eq := eq) (lib := lib) (sorter := sorter) (imports := imports)
        (saved := saved) fits targets readAt (by simpa using writeAt)
      simp only [List.length_append, List.length_cons] at src size
      obtain ⟨left, width, proof⟩ := ih (j := j+1) (before := before ++ [x]) (gap := rest ++ [vacant])
        (by simp; omega) (by simp; omega) (by simp; omega) (by simp)
      refine ⟨left, by simpa using width, ?_⟩
      rw [List.length_cons, forRange, move]
      simp only [resume, Option.bind_eq_bind, Option.bind_some]
      simpa using proof

end Blood.Compiler.Signature.Note
