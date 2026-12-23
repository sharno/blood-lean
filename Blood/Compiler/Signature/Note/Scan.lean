import Blood.Compiler.Signature.Note.Locals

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

theorem table_read {i : Nat} (h : i < d.block.length) :
    d.table[d.front.length + i]? = some d.block[i] := by
  rw [Regions.table, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left h]
  exact List.getElem?_eq_getElem h

theorem inside_eval (ok : Code.Comparisons lib)
    (i : Nat) (lt : i < d.size) {q : ParamPath} (atI : d.table[i]? = some q) :
    inside.eval (meaning eq lib) (finding d m p i d.table) = some (decide (Covers p q)) := by
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp atI
  simp [inside, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, Code.read,
    resolve, Ref.get, meaning, Code.binary, finding, atPosition, inputs, lt, ok.covers]

theorem inside_stop (ok : Code.Comparisons lib) (maximal : d.Maximal p) :
    inside.eval (meaning eq lib) (finding d m p d.stop d.table) = some false := by
  cases tl : d.tail with
  | nil =>
    have same : d.stop = d.size := by simp [Regions.stop, Regions.size, tl]
    simp [inside, Prove.Source.Typed.Term.eval, Code.read, resolve, Ref.get, meaning,
      Code.binary, finding, same]
  | cons x xs =>
    have lt : d.stop < d.size := by simp [Regions.stop, Regions.size, tl]
    have atI : d.table[d.stop]? = some x := by
      rw [Regions.table, tl, Regions.stop, ← List.length_append]
      exact read_boundary _ _ _
    rw [inside_eval ok _ lt atI, decide_eq_false (maximal.outside x (by rw [tl]; rfl))]

/-- The scan visits every covered entry exactly once. It tests the
first non-descendant, or short-circuits on the vector length. -/
theorem run_scan (ok : Code.Comparisons lib) (maximal : d.Maximal p) (cap : Fits d) :
    scan.run (runtime eq lib sorter imports) d.size (finding d m p d.front.length d.table) =
      some (.normal, finding d m p d.stop d.table) := by
  let state := fun i => finding d m p (d.front.length + i) d.table
  rw [scan, Stmt.run]
  apply Prove.Source.Typed.Control.repeat_count (n := d.block.length) state
    (by unfold Regions.size; omega)
  · intro i le
    dsimp only [state]
    by_cases lt : i < d.block.length
    · erw [inside_eval (eq := eq) (lib := lib) (m := m) (p := p) ok _
        (by unfold Regions.size; omega) (table_read lt)]
      rw [decide_eq_true lt, decide_eq_true (maximal.inside _ (List.getElem_mem lt))]
      rfl
    · have same : i = d.block.length := by omega
      subst i
      erw [inside_stop (eq := eq) (lib := lib) (m := m) ok maximal]
      simp
  · intro i lt
    have fits : d.front.length + i + 1 < 2^64 := by
      unfold Fits Regions.size at cap
      omega
    simp [state, finding, Stmt.run, Prove.Source.Typed.Term.eval, Code.read, slot,
      resolve, Ref.get, Ref.set, Option.get, runtime, meaning, Code.binary, Code.literal, fits,
      ← Nat.add_assoc]

end Blood.Compiler.Signature.Note
