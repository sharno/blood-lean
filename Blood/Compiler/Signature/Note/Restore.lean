import Blood.Compiler.Signature.Note.Back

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

/-- Exactly the original number of survivors is moved back. -/
theorem put_back_all (cap : Fits d) (removed : 0 < d.removed m p)
    (old : ParamPath) (work extra : List ParamPath)
    (room : work.length = (d.retained m p).length) :
    ∃ discarded, forRange (runIndex eq lib sorter imports d.size putBack)
        0 (d.retained m p).length (restoring d m p old (d.retained m p)
          (d.front ++ p :: (work ++ d.tail ++ extra))) =
      some (.normal, restoring d m p old discarded (d.result m p ++ extra)) := by
  have limit := Nat.le_trans (destination_le removed) d.stop_le
  have safe : (d.front ++ [p]).length + (d.retained m p).length < 2^64 := by
    unfold Fits at cap
    unfold destination at limit
    simp; omega
  obtain ⟨finalState, _, run⟩ := restore_range (eq := eq) (lib := lib)
    (sorter := sorter) (imports := imports) (m := m) (p := p) (old := old)
    (d := d) (holes := []) (j := 0) (tail := d.tail ++ extra) rfl (by simp) room safe
  exact ⟨finalState, by simpa [Regions.result] using run⟩

/-- The final truncation removes just the remaining gap, including
when that gap is already empty. -/
theorem run_restore (cap : Fits d) (removed : 0 < d.removed m p) (old : ParamPath)
    (work extra : List ParamPath) (room : work.length = (d.retained m p).length) :
    ∃ discarded, restore.run (runtime eq lib sorter imports) d.size
      (restoring d m p old (d.retained m p) (d.front ++ p :: (work ++ d.tail ++ extra))) =
      some (.normal, restoring d m p old discarded (d.result m p)) := by
  obtain ⟨discarded, run⟩ := put_back_all (eq := eq) (lib := lib) (sorter := sorter)
    (imports := imports) cap removed old work extra room
  have fits : d.size + 1 < 2^64 := cap
  have subtract : d.removed m p ≤ d.size + 1 := by
    have := d.partition m p
    unfold Regions.size
    omega
  refine ⟨discarded, ?_⟩
  rw [restore, Stmt.run]
  have range :
      (Stmt.range (A := actions) (r := none) (Γ := replaced) "j" .infer
        (.lit .zero) (.one .count (read "kept")) putBack).run (runtime eq lib sorter imports)
          d.size (restoring d m p old (d.retained m p)
            (d.front ++ p :: (work ++ d.tail ++ extra))) =
        some (.normal, restoring d m p old discarded (d.result m p ++ extra)) := run
  rw [range]
  simp [thenDo, Stmt.run, Prove.Source.Typed.Term.eval, Code.read, slot, Slot.get, Slot.set,
    resolve, Ref.get, Ref.set, Option.get, runtime, meaning, Code.binary, Code.literal, mutate,
    restoring, moving, buffer, counting, finding, atPosition, inputs, fits, subtract,
    ← d.result_length m p]

end Blood.Compiler.Signature.Note
