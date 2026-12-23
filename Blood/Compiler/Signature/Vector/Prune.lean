import Blood.Compiler.Signature.Vector.Top

namespace Blood.Compiler.Signature.Vector
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)
open Prove.Source.Typed.Control (repeatWhile resume)

variable {eq : Equality} {lib : Calls} {sorter : Sorter} {imports : Imports}
    {f : Form} {n r w fuel : Nat} {ps kept gap rest paths : List ParamPath}
    {p q : ParamPath} {stack : List Nat} {arg : Arg f}

/-- The loop body may be called fewer times than the original bound.
The budget handed to each nested command remains fixed. -/
def popLoop (eq : Equality) (lib : Calls) (sorter : Sorter) (imports : Imports)
    (fuel count : Nat) (s : Env (current f)) :=
  repeatWhile (fun env => (testPop.eval (meaning eq lib) env).map id)
    ((Stmt.discardOrBreak (A := actions) (r := none) (.pop (slot (Γ := current f) "stack"))).run
      (runtime eq lib sorter imports) fuel) count s

theorem popLoop_ok (ok : Code.Comparisons lib) (active : Points kept stack paths)
    (atR : ps[r]? = some p) (front : kept <+: ps) {count : Nat}
    (enough : stack.length ≤ count) :
    ∃ after, popLoop eq lib sorter imports fuel count (frame n r w stack ps arg) =
      some (.normal, frame n r w after ps arg) ∧
      Points kept after (Compact.prune p paths) ∧ after.length ≤ stack.length := by
  induction active generalizing count with
  | empty =>
    refine ⟨[], ?_, .empty, Nat.le_refl _⟩
    cases count <;> rw [popLoop, repeatWhile, pop_empty] <;> rfl
  | @push stack paths i q valid hit ih =>
    obtain ⟨tail, e⟩ := front
    have found : ps[i]? = some q := e ▸ read_front hit tail
    cases count with
    | zero => simp at enough
    | succ count =>
      simp only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] at enough
      rw [popLoop, repeatWhile, pop_test ok found atR]
      by_cases h : Covers q p
      · refine ⟨stack ++ [i], ?_, ?_, Nat.le_refl _⟩
        · rw [decide_eq_true h]; rfl
        · simpa [Compact.prune, h] using Points.push valid hit
      · obtain ⟨after, result, smaller, bound⟩ := ih enough
        refine ⟨after, ?_, ?_, by simp; omega⟩
        · rw [decide_eq_false h, pop_succeeds]
          simp only [Option.map_some, id_eq, Bool.not_false, Option.bind_eq_bind,
            Option.bind_some, ite_true, resume]
          exact result
        · simpa [Compact.prune, h] using smaller

/-- The while loop realizes the abstract stack operation, without
changing the read or write cursor, the table or the held partition. -/
theorem run_prune (ok : Code.Comparisons lib) (active : Points kept stack paths)
    (atR : ps[r]? = some p) (front : kept <+: ps) (enough : stack.length ≤ fuel) :
    ∃ after, prune.run (runtime eq lib sorter imports) fuel (frame n r w stack ps arg) =
      some (.normal, frame n r w after ps arg) ∧
      Points kept after (Compact.prune p paths) ∧ after.length ≤ stack.length :=
  popLoop_ok ok active atR front enough

end Blood.Compiler.Signature.Vector
