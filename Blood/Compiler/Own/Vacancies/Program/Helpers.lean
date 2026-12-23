import Blood.Compiler.Own.Vacancies.Program.Join

namespace Blood.Compiler.Own.Vacancies.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Term.eval Actuals.eval)
open Prove.Source.Typed.Control (Stmt Routine inject thenDo unbind resume forList)
open Signature.Vector (appendOne)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- All four key fields, independent of uncertainty. -/
theorem same_exact (lib : Imports) (a b : Row) :
    same.run (runtime lib) 0 (a, b, ()) = some (a.key == b.key) := by
  obtain ⟨⟨⟨p, xs⟩, l, i⟩, x⟩ := a
  obtain ⟨⟨⟨q, ys⟩, m, j⟩, y⟩ := b
  simp [same, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval,
    read, ref, resolve, Ref.get, runtime, meaning, unary, binary, inject]
  by_cases hp : p = q <;> by_cases hl : l = m <;> by_cases hi : i = j <;>
    simp [hp, hl, hi] <;> grind

/-- Slot identity retains the path and the full vector in order. -/
theorem slot_exact (lib : Imports) (v : Row) (p : Id) (xs : List ValueId) :
    slot.run (runtime lib) 0 (v, p, xs, ()) = some (v.key.slot == ⟨p, xs⟩) := by
  obtain ⟨⟨⟨q, ys⟩, l, i⟩, x⟩ := v
  simp [slot, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval,
    read, ref, resolve, Ref.get, runtime, meaning, unary, binary, inject]
  split <;> simp_all <;> grind

/-- Both vector reads are checked, in source order. -/
theorem path_exact (lib : Imports) (g : List Binding) (d : List Id) (p : Nat) :
    path.run (runtime lib) 0 (g, d, p, ()) = (g[p]?).bind (fun v => d[v.path]?) := by
  simp [path, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval, read, ref, resolve,
    Ref.get, runtime, meaning, unary, binary, inject]
  cases g[p]? with
  | none => rfl
  | some v => cases h : d[v.path]? <;> simp [h]

/-- The value projection, including failure at an unbound temporary. -/
def collect (m : List ValueId) : List (Step Nat) → Option (List ValueId)
  | [] => some []
  | .index i :: rest => do
    let v ← m[i]?
    return v :: (← collect m rest)
  | .field _ :: rest | .payload .. :: rest | .unionField _ :: rest | .deref :: rest =>
    collect m rest

/-- One iteration sheds the pattern binding and loop local on exit. -/
def indexLoop (lib : Imports) (x : Step Nat) (env : Environment Value outArgs) :=
  unbind (indexStep.run (runtime lib) 0 (x, env))

theorem index_loop (lib : Imports) (xs : List (Step Nat)) (acc : List ValueId)
    (g : List Binding) (m : List ValueId) (p : Nat) (fits : acc.length + xs.length < 2^64) :
    forList (indexLoop lib) xs (acc, g, m, p, ()) =
      (collect m xs).map fun vs => (.normal, acc ++ vs, g, m, p, ()) := by
  induction xs generalizing acc with
  | nil => simp [forList, collect]
  | cons x xs ih =>
    rw [List.length_cons] at fits
    cases x with
    | field | deref | unionField | payload =>
      exact ih acc (by omega)
    | index i =>
      have room : acc.length + 1 < 2^64 := by omega
      cases hit : m[i]? with
      | none =>
        simp [forList, indexLoop, indexStep, Stmt.run, Prove.Source.Typed.Term.eval,
          runtime, meaning, read, ref, resolve, Ref.get, select, unary, binary, act,
          unbind, resume, Prove.Source.Typed.prepend, hit, collect]
      | some v =>
        have one : indexLoop lib (.index i) (acc, g, m, p, ()) =
            some (.normal, acc ++ [v], g, m, p, ()) := by
          simp [indexLoop, indexStep, Stmt.run, Prove.Source.Typed.Term.eval,
            runtime, meaning, read, ref, resolve, Ref.get, Ref.set, select, unary, binary, act,
            unbind, Prove.Source.Typed.prepend, Prove.Source.Typed.Control.dropBindings,
            hit, appendOne, room]
        rw [forList, one, resume]
        change forList (indexLoop lib) xs (acc ++ [v], g, m, p, ()) = _
        rw [ih _ (by simp; omega)]
        cases h : collect m xs <;> simp [collect, hit, h]

theorem indices_exact (lib : Imports) (g : List Binding) (m : List ValueId) (p : Nat)
    (fits : ∀ b ∈ g, b.place.steps.length < 2^64) :
    indices.run (runtime lib) 0 (g, m, p, ()) =
      (g[p]?).bind (fun b => collect m b.place.steps) := by
  cases get : g[p]? with
  | none =>
    simp [indices, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval, literal,
      runtime, meaning, read, ref, resolve, Ref.get, binary, get, thenDo, unbind]
  | some b =>
    have loop := index_loop lib b.place.steps [] g m p
      (by simpa using fits b (List.mem_of_getElem? get))
    simp [indices, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval, literal,
      runtime, meaning, read, ref, resolve, Ref.get, binary, unary, get]
    erw [loop]
    cases collect m b.place.steps <;> simp [thenDo, unbind, inject]

end Blood.Compiler.Own.Vacancies.Program
