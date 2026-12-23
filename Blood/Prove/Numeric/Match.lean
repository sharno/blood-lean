import Blood.Prove.Numeric.Bindings

namespace Blood.Prove.Numeric

/-- A conditional alternative cannot discharge the coverage obligation.
Its test sees the same local variables as the branch body. -/
inductive ArmGuard (Γ : Context) where
  /-- No further test. -/
  | always
  /-- A guard in the pattern's extended context. -/
  | whenTrue (condition : Code Γ .bool)

/-- One typed alternative of a payload match. -/
structure Alternative (Γ : Context) (k r : Kind) where
  /-- Bound names and the runtime extractor. -/
  pattern : Pattern k
  /-- Optional condition, evaluated only after a successful match. -/
  condition : ArmGuard (pattern.names ++ Γ)
  /-- The expected result type is the same in every branch. -/
  body : Code (pattern.names ++ Γ) r

namespace Alternative

variable {Γ : Context} {k r : Kind}

/-- Only unconditional alternatives count towards shape coverage. -/
def handles (a : Alternative Γ k r) (f : Form) : Bool :=
  match a.condition with
  | .always => a.pattern.covers f
  | .whenTrue _ => false

/-- The outer option says whether to stop searching. If the guard or
the body fails, stop with an inner none. Never try the next pattern
after a primitive failure. -/
def attempt (a : Alternative Γ k r) (x : k.Value) (env : Frame Γ) :
    Option (Option r.Value) := do
  let frame := prepend (← a.pattern.extract x) env
  match a.condition with
  | .always => some (a.body frame)
  | .whenTrue test =>
    match test frame with
    | some true => some (a.body frame)
    | some false => none
    | none => some none

/-- All runtime constructor combinations have a fallback. -/
def exhaustive (xs : List (Alternative Γ k r)) : Bool :=
  (forms k).all fun f => xs.any fun row => row.handles f

theorem attempt_some {a : Alternative Γ k r} {x : k.Value}
    (covers : a.handles (form k x)) (env : Frame Γ) :
    (a.attempt x env).isSome := by
  rcases a with ⟨pat, test, body⟩
  cases test with
  | always =>
    change pat.covers (form k x) = true at covers
    rw [← pat.exactShape] at covers
    obtain ⟨values, eq⟩ := Option.isSome_iff_exists.mp covers
    simp only [attempt, eq, Option.bind_eq_bind, Option.bind_some, Option.isSome_some]
  | whenTrue => contradiction

/-- Successful coverage checking rules out the missing-arm outcome for
all values. This property is independent of body and guard totality. -/
theorem no_miss {xs : List (Alternative Γ k r)} (ok : exhaustive xs)
    (x : k.Value) (env : Frame Γ) : (xs.findSome? (·.attempt x env)).isSome := by
  obtain ⟨arm, member, handlesTag⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp ok _ (form_mem k x))
  have selected := attempt_some handlesTag env
  clear ok handlesTag
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.findSome?_cons]
    cases h : a.attempt x env with
    | some v => rfl
    | none =>
      rcases List.mem_cons.mp member with eq | rest
      · subst a
        rw [h] at selected
        contradiction
      · exact ih rest

/-- Dispatch in source order after checking all arms. -/
def compile (input : Code Γ k) (xs : List (Alternative Γ k r)) : Option (Term Γ) := do
  guard (exhaustive xs)
  return ⟨r, fun env => do
    let x ← input env
    (xs.findSome? (·.attempt x env)).join⟩

end Alternative

/-- Test a constructor without introducing any new locals. -/
def checkTag {Γ : Context} (term : Term Γ) (pattern : Surface.Expr) : Option (Term Γ) := do
  let test ← Pattern.selector term.type pattern
  return unary term.run .bool fun x => some (test (form term.type x))

end Blood.Prove.Numeric
