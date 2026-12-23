import Blood.Compiler.Signature.Code.Iteration

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)

set_option maxRecDepth 8192

variable {eq : Equality} (lib : Calls) {i : Nat} {a b : ParamPath} {xs ys : List Key}

theorem check_steps (correct : Exact eq) (left : i < xs.length) (right : i < ys.length) :
    checkSteps.run (meaning eq lib) (i, xs, ys, ()) =
      some (if xs[i] = ys[i] then .next else .leave false) := by
  unfold Exact at correct
  simp [checkSteps, checkPair, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval,
    read, resolve, Ref.get, meaning, binary, unary, literal, left, right, correct]
  split <;> simp_all

theorem check_paths (correct : Exact eq) (left : i < a.steps.length)
    (right : i < b.steps.length) :
    checkPaths.run (meaning eq lib) (i, a, b, ()) =
      some (if a.steps[i] = b.steps[i] then .next else .leave false) := by
  unfold Exact at correct
  simp [checkPaths, checkPair, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval,
    read, resolve, Ref.get, meaning, binary, unary, literal, left, right, correct]
  split <;> simp_all

theorem visit_order (eq : Equality) (n lim m : Nat) (left : i < xs.length)
    (right : i < ys.length) :
    visitOrder.run (meaning eq lib) (i, m, lim, xs, ys, n, ()) =
      some (onOrder id (compare xs[i] ys[i])) := by
  simp [visitOrder, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval,
    read, resolve, Ref.get, meaning, binary, left, right]
  cases compare xs[i] ys[i] <;> rfl

theorem visit_handle (eq : Equality) (a : ParamPath) (mode : Bool) (right : i < b.steps.length) :
    checkHandle.run (meaning eq lib) (i, a, b, mode, ()) =
      some (if handle b.steps[i] then .leave false else .next) := by
  simp [checkHandle, crossing, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval,
    read, resolve, Ref.get, meaning, binary, unary, right]
  cases b.steps[i] <;> rfl

end Blood.Compiler.Signature.Code
