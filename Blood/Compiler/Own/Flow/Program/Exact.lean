import Blood.Compiler.Own.Flow.Program.Params

namespace Blood.Compiler.Own.Flow.Program
open Overlap (Key)
open Raw (State)
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Routine Output Outcome)
open Surface (Expr)
open Prove.Source.Typed.Control (forRange repeatMatch resume unbind thenDo inject)
open Prove.Source.Typed (prepend)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {lib : Calls} {d : Domains} {tail : Scope} {xs rest : List Key} {n : Nat} {x : Key}

theorem run_child (d : Domains) (i : Id) (x : Key) :
    child.run (runtime lib) 0 (d, i, x, ()) = some (d.tree.children ⟨i, x⟩) := rfl

/-- State under the current index variable. The original base is
immutable even after cur has advanced. -/
abbrev current (tail : Scope) := ("cur", Kind.raw .pathId) :: (extendArgs ++ tail)

/-- One loop step with the range index dropped on exit. -/
def next (lib : Calls) (index : Nat) (env : Environment Value (current tail)) :
    Outcome (Environment Value (current tail)) (Option Id) :=
  unbind ((advance (tail := tail)).run (runtime lib) 0 (index, env))

theorem next_eq (readStep : xs[n]? = some x) (cur start : Id) (args : Environment Value tail) :
    next (tail := tail) lib n (cur, d, start, xs, args) =
      some (match d.tree.children ⟨cur, x⟩ with
        | none => (.returned none, cur, d, start, xs, args)
        | some j => (.normal, j, d, start, xs, args)) := by
  cases h : d.tree.children ⟨cur, x⟩ <;>
    simp [next, advance, childExpr, Stmt.run, Prove.Source.Typed.Term.eval,
      read, ref, resolve, Ref.get, Ref.set, runtime, meaning, unary, binary, literal,
      Raw.Source.binary, Raw.Source.literal, readStep, h, unwrap, unbind]
  rfl

theorem range_exact (lib : Calls) (d : Domains) (start cur : Id) (args : Environment Value tail)
    (remaining : xs.drop n = rest) :
    ∃ flag j, forRange (next (tail := tail) lib) n rest.length (cur, d, start, xs, args) =
      some (flag, j, d, start, xs, args) ∧
      ((flag = .normal ∧ follow d.tree cur rest = some j) ∨
        (flag = .returned none ∧ follow d.tree cur rest = none)) := by
  induction rest generalizing n cur with
  | nil => exact ⟨.normal, cur, rfl, .inl ⟨rfl, rfl⟩⟩
  | cons x rest ih =>
    have head : xs[n]? = some x := by rw [← List.head?_drop, remaining]; rfl
    have tailEq : xs.drop (n+1) = rest := by rw [← List.tail_drop, remaining]; rfl
    rw [List.length_cons, forRange, next_eq head, follow, List.foldlM_cons]
    cases hit : d.tree.children ⟨cur, x⟩ with
    | none => exact ⟨_, cur, rfl, .inr ⟨rfl, rfl⟩⟩
    | some j =>
      obtain ⟨flag, finalId, ran, result⟩ := ih j tailEq
      exact ⟨flag, finalId, ran, result⟩

theorem walk_exact {first : Term (current tail) (.raw .size)}
    (d : Domains) (start : Id) (xs : List Key) (args : Environment Value tail)
    (pos : first.eval (meaning lib) (start, d, start, xs, args) = some n) :
    (walk (tail := tail) first).run (runtime lib) 0 (d, start, xs, args) =
      some (.returned (follow d.tree start (xs.drop n)), d, start, xs, args) := by
  obtain ⟨flag, j, ran, result⟩ :=
    range_exact (tail := tail) lib d start start args (xs := xs) (n := n) rfl
  rw [List.length_drop] at ran
  simp only [walk, Stmt.run, Prove.Source.Typed.Term.eval, read, ref, resolve, runtime,
    meaning, unary, Raw.Source.unary, Option.bind_eq_bind, Option.bind_some]
  erw [pos]
  simp only [Option.bind_some]
  erw [ran]
  rcases result with ⟨rfl, hit⟩ | ⟨rfl, hit⟩ <;> rw [hit] <;> rfl

theorem run_extend (d : Domains) (i : Id) (xs : List Key) :
    extend.run (runtime lib) 0 (d, i, xs, ()) = some (follow d.tree i xs) := by
  rw [Routine.run]
  erw [walk_exact (lib := lib) (tail := []) (first := .lit .zero) (n := 0) d i xs () rfl]
  rfl

theorem run_extendFrom (d : Domains) (i : Id) (xs : List Key) (n : Nat) :
    extendFrom.run (runtime lib) 0 (d, i, xs, n, ()) = some (follow d.tree i (xs.drop n)) := by
  rw [Routine.run]
  erw [walk_exact (lib := lib) (tail := [("start", .raw .size)])
    (first := read "start") (n := n) d i xs (n, ()) rfl]
  rfl

end Blood.Compiler.Own.Flow.Program
