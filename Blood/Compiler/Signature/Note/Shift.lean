import Blood.Compiler.Signature.Note.Tail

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

/-- There are exactly enough slots for the new path and survivors
before the start of the still unread part of the vector. -/
theorem room {block : List ParamPath} (len : block.length = d.block.length)
    (removed : 0 < d.removed m p) :
    ∃ old work gap, block = old :: (work ++ gap) ∧
      work.length = (d.retained m p).length ∧ gap.length + 1 = d.removed m p := by
  have parts := d.partition m p
  cases block with
  | nil => simp at len; omega
  | cons old rest =>
    rw [List.length_cons] at len
    refine ⟨old, rest.take (d.retained m p).length, rest.drop (d.retained m p).length,
      by simp, List.length_take_of_le (by omega), ?_⟩
    rw [List.length_drop]
    omega

/-- Standard half-open range semantics on indices 0 .. n-end_cov. -/
theorem shift_source (saved ps : List ParamPath) :
    shiftTail.run (runtime eq lib sorter imports) d.size (moving d m p saved ps) =
      if destination d m p < d.stop then
        forRange (runIndex eq lib sorter imports d.size moveTail) 0 d.tail.length
          (moving d m p saved ps)
      else some (.normal, moving d m p saved ps) := by
  have amount : d.size - d.stop = d.tail.length := Nat.add_sub_cancel_left _ _
  simp [shiftTail, Stmt.run, Prove.Source.Typed.Term.eval, Code.read, resolve, Ref.get,
    runtime, meaning, Code.binary, Code.literal, moving, buffer, counting, d.stop_le, amount]
  rfl

theorem run_shift (cap : Fits d) (before gap saved : List ParamPath)
    (dst : before.length = destination d m p) (src : (before ++ gap).length = d.stop) :
    ∃ leftover : List ParamPath, leftover.length = gap.length ∧
      shiftTail.run (runtime eq lib sorter imports) d.size (moving d m p saved
        (before ++ gap ++ d.tail)) =
        some (.normal, moving d m p saved (before ++ d.tail ++ leftover)) := by
  rw [shift_source]
  by_cases positive : 0 < gap.length
  · have lt : destination d m p < d.stop := by rw [List.length_append] at src; omega
    have size : (before ++ gap ++ d.tail).length = d.size := by
      rw [List.length_append, src]
      rfl
    rw [ite_eq_left lt]
    exact shift_range cap dst src size positive
  · have empty : gap = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst gap
    refine ⟨[], rfl, ?_⟩
    rw [List.append_nil, dst] at src
    simp [src]

end Blood.Compiler.Signature.Note
