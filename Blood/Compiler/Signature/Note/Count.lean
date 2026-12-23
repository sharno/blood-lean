import Blood.Compiler.Signature.Note.Scan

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

theorem table_member {seen rest : List ParamPath} {x : ParamPath}
    (splitAt : d.block = seen ++ x :: rest) :
    d.table[d.front.length + seen.length]? = some x := by
  rw [Regions.table, splitAt, ← List.append_assoc, List.append_assoc (d.front ++ seen),
    List.cons_append, ← List.length_append]
  exact read_boundary _ _ _

theorem count_step (ok : Code.Comparisons lib) (cap : Fits d)
    (seen : List ParamPath) (x : ParamPath) (rest : List ParamPath)
    (splitAt : d.block = seen ++ x :: rest) :
    runIndex eq lib sorter imports d.size countOne (d.front.length + seen.length)
      (counting d m p (Regions.losses m p seen) d.table) =
      some (.normal, counting d m p (Regions.losses m p (seen ++ [x])) d.table) := by
  have fits : Regions.losses m p seen + 1 < 2^64 := by
    have le : Regions.losses m p seen ≤ seen.length := List.length_filter_le _ _
    unfold Fits Regions.size at cap
    rw [splitAt, List.length_append, List.length_cons] at cap
    omega
  have update : Regions.losses m p (seen ++ [x]) =
      if Subsumes m p x then Regions.losses m p seen + 1 else Regions.losses m p seen := by
    simp [Regions.losses, List.filter_append]
    split <;> simp_all
  rw [update]
  simp [runIndex, countOne, Stmt.run, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval,
    Code.read, slot, resolve, Ref.get, Ref.set, Option.get, runtime, meaning, Code.binary,
    Code.literal, counting, finding, atPosition, inputs, table_member splitAt,
    ok.subsumes, fits, unbind]
  split <;> exact ⟨_, rfl⟩

/-- The first range computes the deletion count without touching set. -/
theorem run_count (ok : Code.Comparisons lib) (cap : Fits d) :
    count.run (runtime eq lib sorter imports) d.size (counting d m p 0 d.table) =
      some (.normal, counting d m p (d.removed m p) d.table) := by
  have loop := Prove.Source.Typed.Control.range_partition
    (step := runIndex eq lib sorter imports d.size countOne) d.block d.front.length
    (fun seen _ => counting d m p (Regions.losses m p seen) d.table) (count_step ok cap)
  rw [count, Stmt.run]
  have len : d.stop - d.front.length = d.block.length := Nat.add_sub_cancel_left _ _
  change forRange (runIndex eq lib sorter imports d.size countOne) d.front.length
    (d.stop - d.front.length) (counting d m p 0 d.table) = _
  rw [len]
  exact loop

end Blood.Compiler.Signature.Note
