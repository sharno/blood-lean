import Blood.Compiler.Signature.Note.Restore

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

/-- Preparing the hole for p, shifting, installing the clone, and
restoring kept together modify just the intended region. -/
theorem run_tailAndRestore (cap : Fits d) (removed : 0 < d.removed m p) (block : List ParamPath)
    (len : block.length = d.block.length) :
    ∃ discarded, tailAndRestore.run (runtime eq lib sorter imports) d.size
      (moving d m p (d.retained m p) (d.front ++ block ++ d.tail)) =
      some (.normal, moving d m p discarded (d.result m p)) := by
  obtain ⟨old, work, gap, e, width, _⟩ := room len removed
  have dst : (d.front ++ old :: work).length = destination d m p := by
    simp [destination, width]; omega
  have src : (d.front ++ old :: work ++ gap).length = d.stop := by
    rw [e, List.length_cons, List.length_append] at len
    simp [Regions.stop]
    omega
  obtain ⟨extra, _, shift⟩ := run_shift (eq := eq) (lib := lib) (sorter := sorter)
    (imports := imports) cap _ _ (d.retained m p) dst src
  have same : d.front ++ block = d.front ++ old :: work ++ gap := by simp [e]
  rw [same, tailAndRestore, Stmt.run, shift]
  obtain ⟨after, done⟩ := run_restore (eq := eq) (lib := lib) (sorter := sorter)
    (imports := imports) cap removed old work extra width
  refine ⟨after, ?_⟩
  simp [thenDo, Stmt.run, Prove.Source.Typed.Term.eval, Code.read, slot, Slot.get, Slot.set,
    resolve, Ref.get, Ref.set, Option.get, runtime, meaning, mutate, Supply.run,
    moving, buffer, counting, finding, atPosition, inputs, exchange_boundary]
  simp only [List.append_assoc] at done
  erw [done]
  rfl

/-- The first insertion slot and the new tail index both fit before the
final binding is evaluated. -/
theorem run_rewrite (ok : Code.Comparisons lib) (cap : Fits d) (removed : 0 < d.removed m p) :
    rewriteRegion.run (runtime eq lib sorter imports) d.size
      (counting d m p (d.removed m p) d.table) =
      some (.normal, counting d m p (d.removed m p) (d.result m p)) := by
  have target := Nat.le_trans (destination_le removed) d.stop_le
  have bound : d.front.length + 1 + (d.retained m p).length < 2^64 := by
    unfold Fits at cap
    unfold destination at target
    omega
  have first : d.front.length + 1 < 2^64 := by omega
  obtain ⟨old, length, collected⟩ := run_collect (eq := eq) (sorter := sorter)
    (imports := imports) (m := m) (p := p) ok cap
  obtain ⟨after, restore⟩ := run_tailAndRestore (eq := eq) (lib := lib) (sorter := sorter)
    (imports := imports) cap removed old length
  rw [rewriteRegion, Stmt.run]
  simp only [Prove.Source.Typed.Term.eval, Option.bind_eq_bind, Option.bind_some, Stmt.run]
  erw [collected]
  simp [thenDo, Prove.Source.Typed.Term.eval, Code.read, resolve, Ref.get,
    runtime, meaning, Code.literal, Code.unary, Code.binary,
    buffer, counting, finding, atPosition, inputs, first, bound]
  simp only [List.append_assoc] at restore
  erw [restore]
  rfl

end Blood.Compiler.Signature.Note
