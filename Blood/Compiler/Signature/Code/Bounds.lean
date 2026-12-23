import Blood.Compiler.Signature.Code.Equality

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

attribute [local simp] Prove.Source.Typed.Context.leave

/-- Comparison length used by the first two source bindings. -/
def count (xs ys : List Key) (n : Nat) := min (min xs.length n) ys.length

/-- Compare the two bounded, equally long slices. -/
def boundedCmp (xs ys : List Key) (n : Nat) :=
  let m := count xs ys n
  compare (xs.take m) (ys.take m)

variable (eq : Equality) (lib : Calls)

theorem run_limit {Γ : Scope} {a b : Term Γ .size} {env : Environment Value Γ}
    {x y : Nat} (left : a.eval (meaning eq lib) env = some x)
    (right : b.eval (meaning eq lib) env = some y) :
    (limit a b).eval (meaning eq lib) env = some (min x y) := by
  rw [limit, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Term.eval, left, right]
  simp [meaning, binary]
  split
  next h => exact congrArg some (Nat.min_eq_left (Nat.le_of_lt h)).symm
  next h => exact congrArg some (Nat.min_eq_right (Nat.le_of_not_lt h)).symm

theorem loop_order (xs ys : List Key) (n lim m : Nat)
    (left : m ≤ xs.length) (right : m ≤ ys.length) :
    iterate (fun i => visitOrder.run (meaning eq lib) (i, m, lim, xs, ys, n, ())) 0 m =
      some (onOrder id (compare (xs.take m) (ys.take m))) := by
  have l : 0 + m ≤ xs.length := by simpa
  have r : 0 + m ≤ ys.length := by simpa
  simpa only [List.drop_zero] using
    (compare_range (step := fun i => visitOrder.run (meaning eq lib) (i, m, lim, xs, ys, n, ()))
       id l r (fun _ _ h => visit_order lib eq n lim m
         (Nat.lt_of_lt_of_le h l) (Nat.lt_of_lt_of_le h r)))

theorem run_compare (xs ys : List Key) (n : Nat) :
    compareN.body.run (meaning eq lib) (xs, ys, n, ()) = some (boundedCmp xs ys n) := by
  let lim := min xs.length n
  let m := count xs ys n
  have left : m ≤ xs.length := Nat.le_trans (Nat.min_le_left lim ys.length) (Nat.min_le_left _ _)
  have right : m ≤ ys.length := Nat.min_le_right _ _
  have head : (limit (.one .len (read "a")) (read "n") : Term (bounded "n") .size).eval
      (meaning eq lib) (xs, ys, n, ()) = some lim := run_limit eq lib rfl rfl
  have more : (limit (read "lim") (.one .len (read "b")) :
      Term (("lim", .size) :: bounded "n") .size).eval
      (meaning eq lib) (lim, xs, ys, n, ()) = some m := run_limit eq lib rfl rfl
  rw [compareN, Prove.Source.Typed.Block.run, head]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Prove.Source.Typed.Block.run, more]
  simp [Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval,
    read, resolve, Ref.get, meaning, literal]
  erw [loop_order eq lib xs ys n lim m left right]
  erw [show compare (xs.take m) (ys.take m) = boundedCmp xs ys n from rfl]
  cases boundedCmp xs ys n <;> rfl

/-- Bind the mode explicitly when calling the routine. -/
def throughFlag : Mode → Bool
  | .plain => false
  | .through => true

theorem run_subsumes (pre : ∀ a b, lib .covers (a, b, ()) = some (decide (Covers a b)))
    (m : Mode) (a b : ParamPath) :
    subsumes.body.run (meaning eq lib) (a, b, throughFlag m, ()) =
      some (decide (Subsumes m a b)) := by
  simp [subsumes, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval, read,
    resolve, Ref.get, meaning, unary, literal, Prove.Source.Typed.Actuals.eval, pre]
  by_cases cover : Covers a b
  · cases m with
    | plain => simp [throughFlag, cover, plain]
    | through =>
      simp [throughFlag, cover]
      have scan := handle_range false (step := fun i =>
        checkHandle.run (meaning eq lib) (i, a, b, true, ()))
        cover.prefixOf.length_le (fun i _ h => visit_handle lib eq a true h)
      erw [scan]
      by_cases h : floor b.steps ≤ a.steps.length
      · simp [h, show Subsumes .through a b from ⟨cover, h⟩]
      · simp [h, show ¬ Subsumes .through a b from fun ok => h ok.long]
  · simp [cover, show ¬ Subsumes m a b from fun ok => cover ok.toCovers]

end Blood.Compiler.Signature.Code
