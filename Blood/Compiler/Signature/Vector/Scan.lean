import Blood.Compiler.Signature.Vector.Layout

namespace Blood.Compiler.Signature.Vector
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)
open Prove.Source.Typed.Control (forRange unbind thenDo resume)

variable {eq : Equality} {lib : Calls} {sorter : Sorter} {imports : Imports}
    {f : Form} {job : Job f} {s : Compact.State} {n r : Nat} {rest : List ParamPath}

/-- Every iteration preserves the physical layout and the exact
abstract state. Sorting is not needed for this correspondence. -/
theorem range_ok (ok : Code.Comparisons lib) (cap : job.reserved + n < 2^64)
    {env : Env (cursors f)} (stored : Stores job n r s rest env) :
    ∃ finalState, forRange (cycle eq lib sorter imports n) r rest.length env =
      some (.normal, finalState) ∧ Stores job n n (Compact.scan job.mode rest s) [] finalState := by
  induction rest generalizing r s env with
  | nil =>
    have endAt : r = n := by
      obtain ⟨_, _, layout, _⟩ := stored
      exact layout.size
    subst r
    exact ⟨env, rfl, stored⟩
  | cons p rest ih =>
    obtain ⟨post, ran, next⟩ := cycle_ok (eq := eq) (sorter := sorter)
      (imports := imports) ok cap stored
    obtain ⟨finalState, result, out⟩ := ih next
    refine ⟨finalState, ?_, out⟩
    rw [List.length_cons, forRange]
    rcases ran with h | h <;> rw [h] <;> exact result

theorem finish_ok {env : Env (cursors f)} (stored : Stores job n n s [] env) :
    unbind (unbind ((finish f).run (runtime eq lib sorter imports) n env)) =
      some (.normal, n, s.kept, job.argument s.moved, ()) := by
  obtain ⟨gap, stack, _, rfl⟩ := stored
  simp [finish, Stmt.run, Prove.Source.Typed.Term.eval, Code.read, slot, Slot.get, Slot.set,
    resolve, Ref.get, Ref.set, runtime, meaning, mutate, state, unbind]
  rfl

theorem run_range (ok : Code.Comparisons lib) (job : Job f)
    (ps : List ParamPath) (cap : job.reserved + ps.length < 2^64) :
    let s := Compact.scan job.mode ps
    unbind (unbind ((compactRange f).run (runtime eq lib sorter imports) ps.length
      (state ps.length 0 [] ps (job.argument [])))) =
      some (.normal, ps.length, s.kept, job.argument s.moved, ()) := by
  have start : Stores job ps.length 0 Compact.initial ps (state ps.length 0 [] ps (job.argument [])) :=
    ⟨[], [], ⟨.empty, Nat.le_refl _, Nat.le_refl _, rfl, Nat.zero_add _⟩, rfl⟩
  obtain ⟨post, ran, stored⟩ := range_ok (eq := eq) (sorter := sorter) (imports := imports)
    ok cap start
  dsimp only
  rw [compactRange, Stmt.run]
  have whole :
      (Stmt.range (A := actions) (r := none) (Γ := cursors f) "r" .explicit (.lit .zero) (read "n") (step (f := f))).run
        (runtime eq lib sorter imports) ps.length (state ps.length 0 [] ps (job.argument [])) =
      some (.normal, post) := ran
  rw [whole]
  exact finish_ok stored

end Blood.Compiler.Signature.Vector
