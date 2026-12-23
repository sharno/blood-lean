import Blood.Compiler.Signature.Vector.Stack

namespace Blood.Compiler.Signature.Vector
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)

variable {eq : Equality} {lib : Calls} {sorter : Sorter} {imports : Imports}
    {f : Form} {n r w fuel : Nat} {ps kept gap rest paths : List ParamPath}
    {p q : ParamPath} {stack : List Nat} {arg : Arg f}

theorem top_eq {i : Nat} (hit : ps[i]? = some q) :
    top.eval (meaning eq lib) (frame n r w (stack ++ [i]) ps arg) = some q := by
  simp [top, Code.pred, Prove.Source.Typed.Term.eval, Code.read,
    resolve, Ref.get, meaning, Code.unary, Code.binary, Code.literal, frame, state, hit]

theorem pop_empty :
    testPop.eval (meaning eq lib) (frame n r w [] ps arg) = some false := by
  simp [testPop, nonempty, Prove.Source.Typed.Term.eval, Code.read, resolve, Ref.get,
    meaning, Code.unary, Code.binary, Code.literal, frame, state]

theorem pop_test (ok : Code.Comparisons lib) {i : Nat} (hit : ps[i]? = some q)
    (atR : ps[r]? = some p) :
    testPop.eval (meaning eq lib) (frame n r w (stack ++ [i]) ps arg) =
      some (!decide (Covers q p)) := by
  have first := top_eq (eq := eq) (lib := lib) (n := n) (r := r)
    (w := w) (stack := stack) (arg := arg) hit
  simp [testPop, nonempty, item, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, Code.read,
    resolve, Ref.get, meaning, Code.unary, Code.binary, Code.literal, frame, state, atR]
  erw [first]
  simp [ok.covers]

/-- Guarded pop returns the same physical stack without its last element. -/
theorem pop_succeeds (i : Nat) :
    (Stmt.discardOrBreak (A := actions) (r := none) (.pop (slot (Γ := current f) "stack"))).run
      (runtime eq lib sorter imports) fuel (frame n r w (stack ++ [i]) ps arg) =
      some (.normal, frame n r w stack ps arg) := by
  have h : (stack ++ [i]).dropLast = stack := by simp
  simp only [Stmt.run, runtime, mutate, slot, Slot.get, Slot.set]
  cases stack with
  | nil => rfl
  | cons x xs =>
    change some (Exit.normal, frame n r w ((x :: xs) ++ [i]).dropLast ps arg) = _
    rw [h]

end Blood.Compiler.Signature.Vector
