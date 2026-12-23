import Blood.Compiler.Infer.Find.Climb

namespace Blood.Compiler.Infer.Program
open Prove.Source (resolve Ref)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Alternatives Exit thenDo unbind dropBindings)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

/-- The original variable and the result of the first pass are held
fixed throughout the second walk. -/
structure Walk where
  /-- Input variable. -/
  input : Var
  /-- Selected representative. -/
  root : Var
  /-- Unused budget of the first pass. -/
  rest : Nat

/-- The unchanged locals of both passes remain in lexical scope. -/
abbrev Walk.args (w : Walk) (t : Table) (v : Var) (n : Nat) :=
  (v, n, w.root, ascending t w.input w.root w.rest)

variable {w : Walk} {t : Table} {v : Var} {row : Slot}

/-- When a guard succeeds the second pass never reads the row. -/
theorem path_stop (fuel left : Nat)
    (stop : v = w.root ∨ v.index ≥ t.rows.slots.length ∨ left = 0) :
    pathBody.run localRuntime fuel (w.args t v left) = some (.stop, w.args t v left) := by
  by_cases root : v = w.root
  · simp [pathBody, Walk.args, Stmt.run, thenDo, unbind, Prove.Source.Typed.Term.eval,
      localRuntime, runtime, meaning, unary, binary, read, resolve, Ref.get, root]
  by_cases out : v.index ≥ t.rows.slots.length
  · simp [pathBody, Walk.args, Stmt.run, thenDo, unbind, Prove.Source.Typed.Term.eval,
      localRuntime, runtime, meaning, unary, binary, read, resolve, Ref.get, root, out]
  have zero : left = 0 := stop.resolve_left root |>.resolve_left out
  simp [pathBody, Walk.args, Stmt.run, thenDo, unbind, Prove.Source.Typed.Term.eval,
    localRuntime, runtime, meaning, unary, binary, read, resolve, Ref.get, root, out, zero]

/-- One direct pointer change, preserving both ranks and the journal. -/
def shorter (t : Table) (root v p : Var) : Table :=
  if p = root then t else { t with rows.slots := t.rows.slots.set v.index (.link root) }

/-- The next variable comes from the original row. -/
def chase (w : Walk) (t : Table) (v : Var) (n : Nat) (s : Slot) :
    Exit Var × Prove.Source.Environment Value pathArgs :=
  match s with
  | .link p => (Exit.skip, w.args (shorter t w.root v p) p n)
  | .unbound .. | .bound .. => (Exit.stop, w.args t v n)

theorem path_step (fuel n : Nat) (different : v ≠ w.root)
    (hit : t.rows.slots[v.index]? = some row) :
    pathBody.run localRuntime fuel (w.args t v (n+1)) = some (chase w t v n row) := by
  obtain ⟨within, eq⟩ := List.getElem?_eq_some_iff.mp hit
  cases row with
  | unbound | bound =>
    simp [pathBody, Walk.args, ascending, Stmt.run, Alternatives.run, thenDo, unbind, dropBindings,
      prepend, Prove.Source.Typed.Term.eval, localRuntime, runtime, meaning, unary, binary, select,
      read, ref, resolve, Ref.get, Ref.set, Nat.not_le.mpr within, within, Column.read, eq, chase,
      different]
  | link p =>
    by_cases same : p = w.root <;>
      simp [pathBody, Walk.args, ascending, Stmt.run, Alternatives.run, thenDo, unbind, dropBindings,
        prepend, Prove.Source.Typed.Term.eval, localRuntime, runtime, meaning, unary, binary, select,
        read, ref, resolve, Ref.get, Ref.set, Nat.not_le.mpr within, within, Column.read, eq, chase,
        different, same, redirect, act, dest, Column.write, shorter]

end Blood.Compiler.Infer.Program
