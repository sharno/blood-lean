import Blood.Compiler.Infer.Union.Compare
import Blood.Compiler.Infer.Union.Rank

namespace Blood.Compiler.Infer.Rule
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Fallible Stmt Transfer thenDo dropBindings)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {lib : Library} {p : Pairing} {a : Arena}

private theorem row_found (rows : Rows) (n : Nat) :
    (rows.read n).isSome = (decide (n < rows.slots.length) && decide (n < rows.ranks.length)) := by
  by_cases s : n < rows.slots.length <;> by_cases r : n < rows.ranks.length <;>
    simp [Rows.read, s, r]

/-- The guard justifies all four physical indexing operations. -/
theorem guard_exact (lib : Library) (i : Inputs) (a : Arena) :
    missing.eval (meaning lib.join) (i.positionsEnv a) =
      some (!(a.table.rows.read i.l.index).isSome || !(a.table.rows.read i.r.index).isSome) := by
  simp [missing, Prove.Source.Typed.Term.eval, meaning, unary, binary, read, resolve, Ref.get,
    Inputs.positionsEnv, Inputs.rootsEnv, row_found]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
  by_cases h : i.r.index < a.table.rows.ranks.length <;> simp_all

/-- Operational requirement at a pair of roots. A malformed table can
still short-circuit before either rank is read. -/
def Safe (a : Arena) (l r : Var) : Prop :=
  l ≠ r → ∀ {x y}, a.table.rows.read l.index = some x →
    a.table.rows.read r.index = some y → CanBump (.order l r x y)

theorem safe_roots {l r : Var} (ranked : Ranked a) (left : Root a.table.rows.slots l)
    (right : Root a.table.rows.slots r) : Safe a l r := by
  intro _ x y hl hr
  have one := ranked.small left (Rows.read_iff.mp hl).2
  have two := ranked.small right (Rows.read_iff.mp hr).2
  unfold CanBump Pairing.order
  split <;> dsimp <;> omega

/-- A successful early exit becomes a unit success at the procedure boundary. -/
def close : Transfer UnifyErr Unit → Except UnifyErr Unit
  | .value () | .leave => .ok ()
  | .failed e => .error e

theorem close_transfer (out : Except UnifyErr Unit) : close (transfer out) = out := by
  cases out <;> rfl

/-- Execution from the two representative variables. Both optional
reads must succeed before reaching the comparison block. -/
theorem roots_exact (linked : Implements lib) (i : Inputs) (room : Space a)
    (safe : Safe a i.l i.r) :
    let out := a.unionRoots i.l i.r
    ∃ result, checkedRoots.run (runtime lib) 0 (i.rootsEnv a) =
      some (result, i.rootsEnv out.2) ∧ close result = out.1 := by
  dsimp only
  by_cases eq : i.l = i.r
  · refine ⟨.leave, ?_, ?_⟩
    · rw [checkedRoots, Fallible.run]
      simp [runtime, meaning, Prove.Source.Typed.Term.eval, binary, read, Ref.get, resolve,
        Inputs.rootsEnv, Arena.unionRoots, eq]
    · simp [close, Arena.unionRoots, eq]
  have guardEval := guard_exact lib i a
  simp only [Inputs.positionsEnv, Inputs.rootsEnv, meaning] at guardEval
  rw [Arena.unionRoots, ite_eq_right eq]
  simp [checkedRoots, Fallible.run, runtime, meaning, Fallible.proceed, Fallible.pop, dropBindings,
    Prove.Source.Typed.Term.eval, binary, unary, read, resolve, Ref.get, Inputs.rootsEnv, eq, guardEval]
  cases left : a.table.rows.read i.l.index with
  | none => simp [close]
  | some x =>
    cases right : a.table.rows.read i.r.index with
    | none => simp [close]
    | some y =>
      have proof := compare_exact linked i eq left right room (safe eq left right)
      simp only [Inputs.positionsEnv, Inputs.rootsEnv, runtime, meaning] at proof
      simp [proof, close_transfer]

end Blood.Compiler.Infer.Rule
