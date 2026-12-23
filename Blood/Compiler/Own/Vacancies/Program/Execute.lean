import Blood.Compiler.Own.Vacancies.Program.Filter

namespace Blood.Compiler.Own.Vacancies.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed.Control (Stmt Routine inject thenDo unbind resume forList forRange Exit)
open Signature.Vector (appendOne)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {lib : Imports} {g : List Binding} {d : List Id} {m : List ValueId} {p : Nat}

/-- Index and path evaluation in source order, with both bounds checks. -/
def lookup (g : List Binding) (d : List Id) (m : List ValueId) (p : Nat) : Option Slot := do
  let v ← g[p]?
  let values ← collect m v.place.steps
  let i ← d[v.path]?
  return ⟨i, values⟩

/-- Imported procedures over these columns. -/
structure Reads (lib : Imports) (g : List Binding) : Prop extends Comparisons lib where
  /-- The ownership map. -/
  path : ∀ d p, lib.path g d p = g[p]?.bind (fun v => d[v.path]?)
  /-- The value table. -/
  indices : ∀ m p, lib.indices g m p = g[p]?.bind (fun v => collect m v.place.steps)

/-- An empty cursor skips all address reads, including out-of-range ones. -/
theorem refill_empty (lib : Imports) (g : List Binding) (d : List Id)
    (m : List ValueId) (p : Nat) :
    refill.runMut (runtime lib) 0 (g, d, m, [], p, ()) = some (false, g, d, m, [], p, ()) := rfl

theorem run_refill (ok : Comparisons lib) (s : Slot)
    (indicesHit : lib.indices g m p = some s.indices)
    (pathHit : lib.path g d p = some s.path)
    (xs : List Row) (fits : xs.length < 2^64) :
    refill.runMut (runtime lib) 0 (g, d, m, xs, p, ()) =
      some ((Vacancies.refill xs s).1, g, d, m, (Vacancies.refill xs s).2, p, ()) := by
  cases xs with
  | nil =>
    rw [refill_empty]
    simp [refill_result, anyHit, anyMaybe, retained]
  | cons x xs =>
    rw [Routine.runMut, refill]
    simp [Stmt.run, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, read, ref,
      resolve, Ref.get, runtime, meaning, unary, binary, invoke, literal, indicesHit, pathHit]
    erw [run_end ok s _ _ _ _ _ fits]
    rfl

/-- Exact result for every resolvable place, observing both the Boolean
answer and the modified cursor, including orders and multiplicities. -/
theorem refill_exact (ok : Reads lib g) {s : Slot} (hit : lookup g d m p = some s)
    (xs : List Row) (fits : xs.length < 2^64) :
    refill.runMut (runtime lib) 0 (g, d, m, xs, p, ()) =
      some ((Vacancies.refill xs s).1, g, d, m, (Vacancies.refill xs s).2, p, ()) := by
  simp only [lookup, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨v, found, vs, vals, i, addr, rfl⟩ := hit
  exact run_refill ok.toComparisons _ (by simp [ok.indices, found, vals])
    (by simp [ok.path, found, addr]) _ fits

theorem refill_missing (ok : Reads lib g) (miss : lookup g d m p = none)
    (x : Row) (xs : List Row) :
    refill.runMut (runtime lib) 0 (g, d, m, x :: xs, p, ()) = none := by
  simp [Routine.runMut, refill, Stmt.run, Prove.Source.Typed.Term.eval,
    Prove.Source.Typed.Actuals.eval, read, ref, resolve, Ref.get, runtime, meaning, unary,
    binary, invoke, literal, ok.indices, ok.path]
  cases found : g[p]? with
  | none => simp [unbind]
  | some v =>
    cases vals : collect m v.place.steps with
    | none => simp [vals, unbind]
    | some vs =>
      have addr : d[v.path]? = none := by
        cases h : d[v.path]? <;> simp_all [lookup]
      simp [addr, unbind]

end Blood.Compiler.Own.Vacancies.Program
