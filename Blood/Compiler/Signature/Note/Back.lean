import Blood.Compiler.Signature.Note.Shift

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

variable {old x dead : ParamPath} {ps out saved mid holes work before tail : List ParamPath} {j : Nat}

/-- The read is from kept. The write is to set at pos+1+j. -/
theorem put_back_step (dst : d.front.length + 1 + j < 2^64)
    (get : exchange saved j vacant = some (x, mid))
    (put : exchange ps (d.front.length + 1 + j) x = some (dead, out)) :
    runIndex eq lib sorter imports d.size putBack j (restoring d m p old saved ps) =
      some (.normal, restoring d m p old mid out) := by
  have offset : d.front.length + 1 < 2^64 := by omega
  simp [runIndex, putBack, carry, Stmt.run, Prove.Source.Typed.Term.eval, Code.read,
    slot, Slot.get, Slot.set, resolve, Ref.get, Ref.set, runtime, meaning, Code.binary,
    Code.literal, mutate, Supply.run, restoring, moving, buffer, counting, finding,
    atPosition, inputs, offset, dst, get, put, unbind]

/-- Restore the temporary buffer in order. The prefix of kept left by
previous moves still has length j, even though it contains no live value
needed by this loop. -/
theorem restore_range (source : holes.length = j) (dst : before.length = d.front.length + 1 + j)
    (room : work.length = saved.length) (fits : before.length + saved.length < 2^64) :
    ∃ discarded : List ParamPath, discarded.length = holes.length + saved.length ∧
      forRange (runIndex eq lib sorter imports d.size putBack) j saved.length
        (restoring d m p old (holes ++ saved) (before ++ (work ++ tail))) =
      some (.normal, restoring d m p old discarded ((before ++ saved) ++ tail)) := by
  induction saved generalizing holes work before j with
  | nil =>
    have e : work = [] := List.eq_nil_of_length_eq_zero room
    subst work
    exact ⟨holes, rfl, by simp [forRange]⟩
  | cons x saved ih =>
    cases work with
    | nil => simp at room
    | cons dead work =>
      have take := exchange_boundary holes saved x vacant
      have give := exchange_boundary before (work ++ tail) dead x
      rw [source] at take
      rw [dst] at give
      have step := put_back_step (eq := eq) (lib := lib) (sorter := sorter)
        (imports := imports) (m := m) (p := p) (old := old) (by omega) take give
      rw [List.length_cons] at fits
      obtain ⟨finalBuffer, len, run⟩ := ih (j := j+1) (holes := holes ++ [vacant])
        (before := before ++ [x]) (work := work) (by simp [source]) (by simp; omega)
        (by simpa using room) (by simp; omega)
      refine ⟨finalBuffer, by simp at len ⊢; omega, ?_⟩
      rw [List.length_cons, forRange, List.cons_append, step]
      simp only [resume, Option.bind_eq_bind, Option.bind_some]
      simpa using run

end Blood.Compiler.Signature.Note
