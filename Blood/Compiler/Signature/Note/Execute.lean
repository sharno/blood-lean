import Blood.Compiler.Signature.Note.Edit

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
    {ps : List ParamPath} {p : ParamPath} {pos : Nat} {m : Mode}

/-- The position test returns for unsorted inputs as well. -/
theorem position_total (cap : ps.length < 2^64) (within : pos ≤ ps.length)
    (m : Mode) (p : ParamPath) : ∃ hit, Search.atPosition m ps p pos = some hit := by
  unfold Search.atPosition
  split
  · exact ⟨true, rfl⟩
  split
  · exact ⟨false, rfl⟩
  cases m with
  | plain =>
    have safe : pos - 1 < ps.length := by omega
    rw [List.getElem?_eq_getElem safe]
    exact ⟨_, rfl⟩
  | through => exact Search.loop_total cap within (by omega) _

theorem run_already (positions : Code.Positions lib) (cap : ps.length < 2^64)
    (fits : p.steps.length < 2^64) (within : pos ≤ ps.length) :
    already.eval (meaning eq lib) (atPosition m p pos ps) = Search.atPosition m ps p pos := by
  simp [already, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval,
    Code.read, resolve, Ref.get, meaning, atPosition, inputs]
  exact positions _ _ _ _ cap fits within

/-- The source defines a total update. Only the empty vector bypasses
the two queries. -/
theorem run_note (ok : Code.Comparisons lib) (bounds : Code.Bounds lib)
    (positions : Code.Positions lib) (valid : Insertion imports)
    (cap : ps.length + 1 < 2^64) (fits : p.steps.length < 2^64) (m : Mode) :
    ∃ out, Search.note m ps p = some out ∧
      Finished (noteIn.body.run (runtime eq lib sorter imports) ps.length (inputs m p ps))
        (inputs m p out) := by
  by_cases empty : ps = []
  · subst ps
    exact ⟨[p], rfl, Or.inr rfl⟩
  have size : ps.length < 2^64 := by omega
  obtain ⟨pos, result, within⟩ := Search.restricted_total p size (Nat.le_refl _)
  change Search.lower ps p = some pos at result
  obtain ⟨hit, answered⟩ := position_total size within m p
  have alreadyAt := run_already (eq := eq) (m := m) positions size fits within
  rw [answered] at alreadyAt
  have nonempty : ps.isEmpty = false := by simp [empty]
  rw [Search.note, nonempty]
  simp [noteIn, Stmt.run, thenDo, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval,
    Code.read, resolve, Ref.get, runtime, meaning, Code.literal, Code.unary, Code.binary,
    inputs, empty, bounds.lower ps p size, result, answered]
  erw [alreadyAt]
  cases hit with
  | true => exact ⟨ps, rfl, Or.inr rfl⟩
  | false =>
    refine ⟨Search.splice m ps p pos, rfl, ?_⟩
    exact (run_splice (eq := eq) (sorter := sorter) (m := m) (p := p) ok valid within cap).pop

/-- Both fallthrough and explicit return implement the pure incremental edit. -/
theorem exec_note (ok : Code.Comparisons lib) (bounds : Code.Bounds lib)
    (positions : Code.Positions lib) (valid : Insertion imports)
    (cap : ps.length + 1 < 2^64) (fits : p.steps.length < 2^64) (m : Mode) :
    noteIn.exec (runtime eq lib sorter imports) ps.length (inputs m p ps) =
      (Search.note m ps p).map (inputs m p) := by
  obtain ⟨_, spec, h⟩ := run_note (eq := eq) (sorter := sorter) ok bounds positions valid cap fits m
  rcases h with h | h <;> rw [Prove.Source.Typed.Control.Routine.exec, h, spec] <;> rfl

end Blood.Compiler.Signature.Note
