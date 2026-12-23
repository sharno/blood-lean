import Blood.Compiler.Own.Vacancies.Program.Search

namespace Blood.Compiler.Own.Vacancies.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed.Control (Stmt Routine inject thenDo unbind resume forList forRange Exit)
open Signature.Vector (appendOne)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {lib : Imports}

/-- An iteration of the destination pass, dropping its loop index. -/
def markLoop (lib : Imports) (i : Nat) (env : Environment Value priorArgs) :=
  unbind (markStep.run (runtime lib) 0 (i, env))

theorem mark_step (ok : Comparisons lib) (f : Frame) (before : List Row)
    (v : Row) (rest : List Row) (n : Nat) (flag : Bool) :
    markLoop lib before.length (n, flag, f.args (before ++ v :: rest)) =
      some (if v.maybe then .skip else .normal, n,
        flag || decide (weaken f.src v ≠ v), f.args (before ++ weaken f.src v :: rest)) := by
  have hit := get_boundary before v rest
  have same : weaken f.src v = v ↔ v.maybe = true ∨ definite f.src v.key.slot = true := by
    obtain ⟨key, b⟩ := v
    cases b <;> simp [weaken]
  unfold markLoop
  rw [markStep, Stmt.run, Stmt.run]
  simp [rows, Prove.Source.Typed.Term.eval, read, ref, resolve, Ref.get, runtime, meaning,
    binary, unary, Frame.args, Frame.read]
  cases h : v.maybe with
  | true =>
    rw [same.mpr (.inl h)]
    simp [Stmt.run, thenDo, unbind]
  | false =>
    simp [thenDo, Stmt.run, Prove.Source.Typed.Term.eval, literal]
    erw [run_search ok f hit]
    cases sure : definite f.src v.key.slot with
    | true =>
      rw [same.mpr (.inr sure)]
      simp [unbind, markEnv, Frame.args]
    | false =>
      simp [unbind, markEnv, Frame.args, weaken, sure]
      grind

theorem mark_loop (ok : Comparisons lib) (f : Frame) (before rest : List Row)
    (n : Nat) (flag : Bool) :
    forRange (markLoop lib) before.length rest.length (n, flag, f.args (before ++ rest)) =
      some (.normal, n, flag || decide (rest.map (weaken f.src) ≠ rest),
        f.args (before ++ rest.map (weaken f.src))) := by
  induction rest generalizing before flag with
  | nil => simp [forRange]
  | cons v rest ih =>
    rw [List.length_cons, forRange, mark_step ok]
    have cont := ih (before ++ [weaken f.src v]) (flag || decide (weaken f.src v ≠ v))
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at cont
    cases v.maybe <;> simp only [resume, Option.bind_eq_bind, Option.bind_some, ite_true,
      Bool.false_eq_true, ite_false, cont] <;>
      simp [Bool.or_assoc, decide_not]

/-- Finishing the outer pass, including the empty range. -/
theorem mark_all (ok : Comparisons lib) (f : Frame) (xs : List Row) :
    forRange (markLoop lib) 0 xs.length (xs.length, false, f.args xs) =
      some (.normal, xs.length, decide (xs.map (weaken f.src) ≠ xs),
        f.args (xs.map (weaken f.src))) := by
  simpa using mark_loop ok f [] xs xs.length false

end Blood.Compiler.Own.Vacancies.Program
