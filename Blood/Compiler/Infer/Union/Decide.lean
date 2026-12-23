import Blood.Compiler.Infer.Union.Code
import Blood.Compiler.Infer.Union.Link

namespace Blood.Compiler.Infer.Rule
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Fallible Stmt Transfer thenDo dropBindings)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {lib : Library} {p : Pairing} {a : Arena}

/-- The original argument order remains observable in diagnostics. -/
structure Inputs where
  /-- First lookup argument. -/
  x : Var
  /-- Second lookup argument. -/
  y : Var
  /-- Root of the first argument. -/
  l : Var
  /-- Root of the second argument. -/
  r : Var

/-- After the find calls. -/
abbrev Inputs.rootsEnv (i : Inputs) (a : Arena) : Environment Value roots :=
  (i.r, i.l, a, i.x, i.y, ())

/-- After both index calculations. -/
abbrev Inputs.positionsEnv (i : Inputs) (a : Arena) : Environment Value positions :=
  (i.r.index, i.l.index, i.rootsEnv a)

/-- Scope after the rank comparison. -/
abbrev Inputs.locals (i : Inputs) (a : Arena) (p : Pairing) (loses : Bool) :
    Environment Value ranked :=
  (decide (p.high.rank = p.low.rank), p.child.index, p.parent.index, p.parent, loses, i.positionsEnv a)

/-- The source raises this error before either write. -/
def Inputs.error (i : Inputs) (a : Arena) : UnifyErr := .mismatch (a.name i.l) (a.name i.r)

/-- Interpret the optional update as the result of an expression block. -/
def Inputs.decision (i : Inputs) (a : Arena) (p : Pairing) : Transfer UnifyErr (Option Slot) :=
  match p.plan with
  | .ok next => .value next
  | .error () => .failed (i.error a)

theorem diagnostic_id {Γ : Scope} (lib : Library) (env : Environment Value Γ)
    {xs : Term Γ (.vec .ty)} {index : Term Γ .size} {v : Var}
    (names : xs.eval (meaning lib.join) env = some a.tys)
    (pos : index.eval (meaning lib.join) env = some v.index) :
    (diagnostic xs index).eval (meaning lib.join) env = some (a.name v) := by
  by_cases h : v.index < a.tys.length
  · simp [diagnostic, Prove.Source.Typed.Term.eval, names, pos, unary, binary, meaning, h, Arena.name]
  · simp [diagnostic, Prove.Source.Typed.Term.eval, names, pos, unary, binary, meaning, h, Arena.name]

theorem mismatch_exact (lib : Library) (i : Inputs) (a : Arena) (p : Pairing)
    (loses : Bool) (o : Origin) (pk ck : Constraint) :
    let env := (ck, o.site, o.reason, pk, i.locals a p loses)
    mismatch.run (runtime lib) 0 env = some (.failed (i.error a), env) := by
  dsimp only
  have left := diagnostic_id (v := i.l) (a := a) (Γ := child) lib
    (ck, o.site, o.reason, pk, i.locals a p loses)
    (xs := .one .tys (read "inf")) (index := read "ia") rfl rfl
  have right := diagnostic_id (v := i.r) (a := a) (Γ := ("left", .ty) :: child) lib
    (a.name i.l, ck, o.site, o.reason, pk, i.locals a p loses)
    (xs := .one .tys (read "inf")) (index := read "ib") rfl rfl
  simp [mismatch, Fallible.run, runtime, left, right,
    Fallible.pop, Fallible.proceed]
  rfl

end Blood.Compiler.Infer.Rule
