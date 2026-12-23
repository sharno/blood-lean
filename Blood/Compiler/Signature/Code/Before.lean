import Blood.Compiler.Signature.Code.Order

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

attribute [local simp] Prove.Source.Typed.Context.leave

variable (eq : Equality) {lib : Calls}

theorem run_resolve {Γ : Scope} {env : Environment Value Γ}
    {ord : Term Γ .order} {tie : Term Γ .bool} {o : Ordering} {x y : Nat}
    (first : ord.eval (meaning eq lib) env = some o)
    (last : tie.eval (meaning eq lib) env = some (decide (x < y))) :
    (resolveOrder ord tie).eval (meaning eq lib) env =
      some (decide (o.then (compare x y) = .lt)) := by
  rw [resolveOrder, Prove.Source.Typed.Term.eval, first]
  cases o with
  | lt | gt => rfl
  | eq =>
    rw [Ordering.eq_then]
    simp only [Nat.compare_eq_lt]
    exact last

theorem run_prefix_before (cmp : Compares lib) (xs ys : List Key)
    {plen : Nat} (len : plen ≤ ys.length) :
    prefixBefore.body.run (meaning eq lib) (xs, ys, plen, ()) =
      some (decide (compare xs (ys.take plen) = .lt)) := by
  have first : (limit (.one .len (read "a")) (read "plen") :
      Term (bounded "plen") .size).eval (meaning eq lib) (xs, ys, plen, ()) =
      some (min xs.length plen) := run_limit eq lib rfl rfl
  rw [prefixBefore, Prove.Source.Typed.Block.run, first, ← prefix_cmp xs ys len]
  simp only [Option.bind_eq_bind, Option.bind_some, Prove.Source.Typed.Block.run]
  exact run_resolve eq (lib := lib) (cmp xs ys _) rfl

theorem before_inputs (a b : ParamPath) : Before a b ↔
    if a.input ≠ b.input then a.input < b.input else compare a.steps b.steps = .lt := by
  rw [Before, path_order, Ordering.then_eq_lt, Nat.compare_eq_lt, Nat.compare_eq_eq]
  by_cases h : a.input = b.input <;> simp [h]

theorem run_before (cmp : Compares lib) (a b : ParamPath) :
    before.body.run (meaning eq lib) (a, b, ()) = some (decide (Before a b)) := by
  have first : (limit (.one .len (.one .steps (read "a")))
      (.one .len (.one .steps (read "b"))) : Term (pair .path) .size).eval
      (meaning eq lib) (a, b, ()) = some (min a.steps.length b.steps.length) :=
    run_limit eq lib rfl rfl
  rw [before, Prove.Source.Typed.Block.run]
  by_cases same : a.input = b.input
  · have test : (.two .other (.one .input (read "a")) (.one .input (read "b")) :
        Term (pair .path) .bool).eval (meaning eq lib) (a, b, ()) = some false := by
      simp [Prove.Source.Typed.Term.eval, meaning, read, resolve, Ref.get, unary, binary, same]
    rw [test]
    simp only [Option.bind_eq_bind, Option.bind_some, Prove.Source.Typed.Block.run,
      first, before_inputs, same, ne_eq, not_true_eq_false, ite_false]
    rw [← full_cmp a.steps b.steps]
    exact run_resolve eq (lib := lib) (cmp a.steps b.steps _) rfl
  · simp [Prove.Source.Typed.Term.eval, read, resolve, Ref.get, meaning, unary, binary,
      before_inputs, same]

end Blood.Compiler.Signature.Code
