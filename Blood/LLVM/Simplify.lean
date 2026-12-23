import Blood.LLVM.Residual

/-! After specialization all expressions use immutable argument values.
Re-evaluating an identical test along a path must give the same result.
This property would need additional hypotheses for mutable allocations. -/
namespace Blood.LLVM.Residual

/-- Test outcomes on the current path only. -/
abbrev Path := List (Test × Bool)

/-- A history is a set of conditions satisfied by this invocation. -/
def Consistent (args : Args) (path : Path) : Prop :=
  ∀ test b, (test, b) ∈ path → test.eval args = b

/-- Resolve repeated conditions on paths that have already established
their result. Keep a failed requirement as a potentially undefined step.
In particular, no comparison is moved earlier than its first evaluation. -/
def simplify (path : Path) : Plan → Plan
  | .ret value => .ret value
  | .stop answer => .stop answer
  | .require test next =>
    match path.lookup test with
    | some true => simplify path next
    | some false | none => .require test (simplify ((test, true) :: path) next)
  | .branch test yes no =>
    match path.lookup test with
    | some true => simplify path yes
    | some false => simplify path no
    | none => .branch test (simplify ((test, true) :: path) yes)
        (simplify ((test, false) :: path) no)

variable {args : Args} {path : Path} {test : Test} {b : Bool}

theorem Consistent.lookup (ok : Consistent args path) (found : path.lookup test = some b) :
    test.eval args = b := by
  obtain ⟨before, after, rfl, _⟩ := List.lookup_eq_some_iff.mp found
  exact ok test b (by simp)

theorem Consistent.add (ok : Consistent args path) (known : test.eval args = b) :
    Consistent args ((test, b) :: path) := by
  intro other value mem
  rcases List.mem_cons.mp mem with eq | earlier
  · cases eq
    exact known
  · exact ok _ _ earlier

/-- Simplification preserves the exact answer, including stuckness. -/
theorem simplify_correct (p : Plan) (ok : Consistent args path) :
    (simplify path p).eval args = p.eval args := by
  induction p generalizing path with
  | ret | stop => rfl
  | require cond next ih =>
    rw [simplify, Plan.eval]
    cases found : path.lookup cond with
    | some value =>
      cases value with
      | true => rw [ite_eq_left (ok.lookup found)]; exact ih ok
      | false => simp [Plan.eval, ok.lookup found]
    | none =>
      simp only [Plan.eval]
      split
      · rename_i yes
        exact ih (ok.add yes)
      · rfl
  | branch cond yes no iy ino =>
    rw [simplify, Plan.eval]
    cases found : path.lookup cond with
    | some value =>
      cases value with
      | true => rw [ite_eq_left (ok.lookup found)]; exact iy ok
      | false => simp [ok.lookup found, ino ok]
    | none =>
      simp only [Plan.eval]
      split
      · rename_i passed
        exact iy (ok.add passed)
      · rename_i failed
        exact ino (ok.add (Bool.eq_false_iff.mpr failed))

/-- Equality after path simplification implies semantic equality on
every input, independently of which tests occur on any one path. -/
theorem equivalent {p q : Plan} (eq : simplify [] p = simplify [] q) (inputs : Args) :
    p.eval inputs = q.eval inputs := by
  have ok : Consistent inputs [] := by simp [Consistent]
  rw [← simplify_correct p ok, ← simplify_correct q ok, eq]

end Blood.LLVM.Residual
