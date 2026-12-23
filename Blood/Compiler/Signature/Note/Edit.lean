import Blood.Compiler.Signature.Note.Rewrite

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

/-- Contract of the source-checked insertion helper. -/
def Insertion (imports : Imports) : Prop :=
  ∀ (ps : List ParamPath) (i : Nat) (p : ParamPath),
    i ≤ ps.length → ps.length + 1 < 2^64 →
      imports.insert ps i p = some (ps.take i ++ p :: ps.drop i)

/-- A procedure may fall through or return early with the same result.
No unhandled control action or failed operation is permitted. -/
def Finished {σ : Type} (run : Outcome σ Unit) (post : σ) :=
  run = some (.normal, post) ∨ run = some (.returned (), post)

theorem Finished.pop {σ τ : Type} {run : Outcome (τ × σ) Unit} {x : τ} {post : σ}
    (ok : Finished run (x, post)) : Finished (unbind run) post := by
  rcases ok with h | h <;> rw [h]
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem insert_region (valid : Insertion imports) (cap : Fits d) (none : d.removed m p = 0) :
    imports.insert d.table d.front.length p = some (d.result m p) := by
  have within : d.front.length ≤ d.table.length := by simp [Regions.size]; omega
  have width : d.table.length + 1 < 2^64 := by rw [Regions.length]; exact cap
  rw [valid _ _ _ within width, Regions.result, Regions.retained_all none]
  simp [Regions.table]

/-- The zero-deletion case dispatches to the insertion wrapper. Every
other case has space in the original physical vector. -/
theorem run_edit (ok : Code.Comparisons lib) (valid : Insertion imports) (cap : Fits d) :
    Finished (edit.run (runtime eq lib sorter imports) d.size
      (counting d m p (d.removed m p) d.table))
      (counting d m p (d.removed m p) (d.result m p)) := by
  by_cases none : d.removed m p = 0
  · apply Or.inr
    simp [edit, thenDo, Stmt.run, Prove.Source.Typed.Term.eval, Code.read, slot,
      Slot.get, Slot.set, resolve, Ref.get, Ref.set, Option.get, runtime, meaning, Code.literal,
      Code.binary, mutate, counting, finding, atPosition, inputs, none, insert_region valid cap none]
  · apply Or.inl
    simp [edit, thenDo, Stmt.run, Prove.Source.Typed.Term.eval, Code.read, resolve, Ref.get,
      runtime, meaning, Code.binary, Code.literal, counting, none]
    exact run_rewrite ok cap (Nat.pos_of_ne_zero none)

/-- Compose the scans and the physical splice. -/
theorem run_miss (ok : Code.Comparisons lib) (valid : Insertion imports) (cap : Fits d)
    (maximal : d.Maximal p) :
    Finished (miss.run (runtime eq lib sorter imports) d.size
      (atPosition m p d.front.length d.table))
      (atPosition m p d.front.length (d.result m p)) := by
  have scanned := run_scan (eq := eq) (sorter := sorter) (imports := imports) (m := m)
    ok maximal cap
  have counted := run_count (eq := eq) (sorter := sorter) (imports := imports) (m := m)
    (p := p) ok cap
  simp [miss, Stmt.run, Prove.Source.Typed.Term.eval, Code.read, resolve, Ref.get,
    runtime, meaning, Code.unary, Code.literal, atPosition, inputs]
  erw [scanned]
  simp only [thenDo, Option.bind_eq_bind, Option.bind_some]
  erw [counted]
  simp only [Option.bind_some]
  exact (Finished.pop (Finished.pop (Finished.pop
    (run_edit (eq := eq) (sorter := sorter) (m := m) (p := p) ok valid cap))))

/-- A model-level splice is realized by the parser-checked mutable
statement block, for any bounded insertion position. -/
theorem run_splice (ok : Code.Comparisons lib) (valid : Insertion imports)
    {ps : List ParamPath} {pos : Nat} (within : pos ≤ ps.length)
    (cap : ps.length + 1 < 2^64) :
    Finished (miss.run (runtime eq lib sorter imports) ps.length (atPosition m p pos ps))
      (atPosition m p pos (Search.splice m ps p pos)) := by
  have size : (Regions.splitAt ps p pos).size = ps.length := by
    rw [← Regions.length, Regions.split_table]
  have start : (Regions.splitAt ps p pos).front.length = pos := List.length_take_of_le within
  have physical := run_miss (eq := eq) (sorter := sorter) (m := m)
    ok valid (show Fits (Regions.splitAt ps p pos) by unfold Fits; rwa [size])
      (Regions.split_maximal ps p pos)
  rw [size, start, Regions.split_table, Regions.split_result] at physical
  exact physical

end Blood.Compiler.Signature.Note
