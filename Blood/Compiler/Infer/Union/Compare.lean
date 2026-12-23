import Blood.Compiler.Infer.Union.Child

namespace Blood.Compiler.Infer.Rule
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Fallible Stmt Transfer thenDo dropBindings)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {lib : Library} {p : Pairing} {a : Arena}

/-- A completed update either falls through or propagates a diagnostic. -/
def transfer : Except UnifyErr Unit → Transfer UnifyErr Unit
  | .ok () => .value ()
  | .error e => .failed e

theorem finish_exact (linked : Implements lib) (i : Inputs) (loses : Bool)
    (loaded : p.Loaded a) (room : Space a) (safe : CanBump p) :
    let out := a.combine i.l i.r p
    finish.run (runtime lib) 0 (i.locals a p loses) =
      some (transfer out.1, i.locals out.2 p loses) := by
  dsimp only
  rw [finish, Fallible.run, select_exact linked i loses loaded, Inputs.decision, Arena.combine]
  cases p.plan with
  | error e => rfl
  | ok next =>
    simp [Fallible.proceed, Fallible.pop, dropBindings, rows_exact linked i loses next loaded room safe,
      transfer]

/-- All four rank-dependent locals and both original indices are kept
until the final write. In particular a reversed comparison changes
neither the order of the errors nor the equality of ranks. -/
theorem compare_exact (linked : Implements lib) (i : Inputs) {l r : Cell} (distinct : i.l ≠ i.r)
    (left : a.table.rows.read i.l.index = some l) (right : a.table.rows.read i.r.index = some r)
    (room : Space a) (safe : CanBump (.order i.l i.r l r)) :
    let out := a.combine i.l i.r (.order i.l i.r l r)
    compareRanks.run (runtime lib) 0 (i.positionsEnv a) =
      some (transfer out.1, i.positionsEnv out.2) := by
  have proof := finish_exact linked i (decide (l.rank < r.rank)) (Pairing.loaded distinct left right)
    room safe
  have hl := (Rows.read_iff.mp left).2
  have hr := (Rows.read_iff.mp right).2
  simp only [Inputs.locals, Inputs.positionsEnv, Inputs.rootsEnv, runtime, meaning, Pairing.order]
    at proof
  simp [compareRanks, Fallible.run, Fallible.proceed, Fallible.pop, dropBindings, runtime, meaning,
    Prove.Source.Typed.Term.eval, read, Ref.get, resolve, binary, unary,
    Inputs.positionsEnv, Inputs.rootsEnv, hl, hr, Pairing.order]
  by_cases swapped : l.rank < r.rank
  · simp [swapped, hl, hr, UInt8.ne_of_lt swapped, Ne.symm (UInt8.ne_of_lt swapped)] at proof ⊢
    simp [proof]
  · simp [swapped, hl, hr] at proof ⊢
    simp [proof]
    exact (Classical.em _).symm

end Blood.Compiler.Infer.Rule
