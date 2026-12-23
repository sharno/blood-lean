import Blood.Compiler.Signature.Note.Count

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

/-- The second pass moves retained entries into kept, replacing
the physical originals with ordinary vacant records. -/
def cleared (m : Mode) (p : ParamPath) (seen : List ParamPath) :=
  seen.map fun q => if Subsumes m p q then q else vacant

@[simp] theorem cleared_length (m : Mode) (p : ParamPath) (seen : List ParamPath) :
    (cleared m p seen).length = seen.length := by simp [cleared]

/-- The partial buffer contains exactly the surviving prefix. -/
def collecting (d : Regions) (m : Mode) (p : ParamPath) (seen rest : List ParamPath) :
    Env collected :=
  buffer d m p (Regions.survivors m p seen)
    ((d.front ++ cleared m p seen) ++ (rest ++ d.tail))

/-- The physically retained entries of the original table are not
consulted again after collection. -/
theorem collect_step (ok : Code.Comparisons lib) (cap : Fits d)
    (seen : List ParamPath) (x : ParamPath) (rest : List ParamPath)
    (splitAt : d.block = seen ++ x :: rest) :
    runIndex eq lib sorter imports d.size collectOne (d.front.length + seen.length)
        (collecting d m p seen (x :: rest)) =
      some (.normal, collecting d m p (seen ++ [x]) rest) := by
  have fits : (Regions.survivors m p seen).length + 1 < 2^64 := by
    have le : (Regions.survivors m p seen).length ≤ seen.length := List.length_filter_le _ _
    unfold Fits Regions.size at cap
    rw [splitAt, List.length_append, List.length_cons] at cap
    omega
  have moved := exchange_boundary (d.front ++ cleared m p seen) (rest ++ d.tail) x vacant
  rw [List.length_append, cleared_length] at moved
  simp [-List.append_assoc, collecting, runIndex, collectOne, Stmt.run,
    Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, Code.read, slot, Slot.get, Slot.set,
    resolve, Ref.get, Ref.set, runtime, meaning, Code.unary, Code.binary,
    buffer, counting, finding, atPosition, inputs, mutate, Supply.run, moved, ok.subsumes, appendOne, fits]
  split <;> simp_all [unbind, cleared, Regions.survivors, List.filter_append]

/-- Both the empty and nonempty buffer paths supply exactly the
survivors. The block left behind has the original length. -/
theorem run_collect (ok : Code.Comparisons lib) (cap : Fits d) :
    ∃ old : List ParamPath, old.length = d.block.length ∧
      collect.run (runtime eq lib sorter imports) d.size (buffer d m p [] d.table) =
        some (.normal, buffer d m p (d.retained m p) (d.front ++ old ++ d.tail)) := by
  have len : d.stop - d.front.length = d.block.length := Nat.add_sub_cancel_left _ _
  have sub : d.front.length ≤ d.stop := Nat.le_add_right _ _
  by_cases any : d.removed m p < d.block.length
  · have run := Prove.Source.Typed.Control.range_partition
      (step := runIndex eq lib sorter imports d.size collectOne) d.block d.front.length
      (collecting d m p) (collect_step ok cap)
    refine ⟨cleared m p d.block, cleared_length _ _ _, ?_⟩
    simp [collect, Stmt.run, Prove.Source.Typed.Term.eval, Code.read, resolve, Ref.get,
      runtime, meaning, Code.binary, buffer, counting, finding, atPosition, sub, len, any]
    simpa [collecting, Regions.table, Regions.retained, runIndex, buffer, counting, finding,
      atPosition, runtime, meaning] using! run
  · have none : d.retained m p = [] := by
      have := d.partition m p
      exact List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨d.block, rfl, ?_⟩
    rw [none]
    simp [collect, Stmt.run, Prove.Source.Typed.Term.eval, Code.read, resolve, Ref.get,
      runtime, meaning, Code.binary, buffer, counting, finding, atPosition, sub, len, any,
      Regions.table]

end Blood.Compiler.Signature.Note
