import Blood.Compiler.Signature.Sources.Program.Reduce

namespace Blood.Compiler.Signature.Sources.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Routine Alternatives unbind forList resume thenDo)
open Prove.Source.Typed (prepend)

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {lib : Code.Calls} {imp : Imports}

/-- The singleton procedure calls the batch procedure only on a
previously unseen element of a nonempty row. -/
def Single (imp : Imports) : Prop :=
  ∀ (xs : List Origin) (x : Origin), xs.length + 1 < 2^64 →
    imp.merge xs [x] = some (normalize (xs ++ [x]))

theorem exec_add (linked : Single imp) (xs : List Origin) (x : Origin)
    (cap : xs.length + 1 < 2^64) (fixed : normalize xs = xs) :
    add.exec (runtime lib imp) 0 (xs, x, ()) = some (normalize (xs ++ [x]), x, ()) := by
  cases xs with
  | nil =>
    rw [List.nil_append, singleton]
    rfl
  | cons y ys =>
    have more := linked (y :: ys) x cap
    by_cases mem : x ∈ y :: ys
    · rw [duplicate mem, fixed]
      simp only [add, Routine.exec, Stmt.run, thenDo, Prove.Source.Typed.Term.eval, read,
        resolve, runtime, meaning, items, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      simp [Ref.get, mem]
    · simp only [add, Routine.exec, Stmt.run, thenDo, Prove.Source.Typed.Term.eval, read,
        resolve, runtime, meaning, items, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      simp [Ref.get, resolve, mem, mutate, ref, meaning, Prove.Source.Typed.Term.eval,
        Ref.set, more]

end Blood.Compiler.Signature.Sources.Program
