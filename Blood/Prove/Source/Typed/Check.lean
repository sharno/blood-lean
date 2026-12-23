import Blood.Prove.Source.Typed.Block

/-! Read-only validation code with a typed failure effect. A failed Blood
check is an ordinary result. An unavailable primitive or an out-of-bounds
access yields no result and cannot certify rejection. -/

namespace Blood.Prove.Source.Typed

/-- Validation may finish normally or raise a diagnostic at the first error. -/
inductive Verdict (ε : Type) where
  /-- Continue with the next check. -/
  | passed
  /-- Exit at this diagnostic. -/
  | failed (error : ε)
deriving DecidableEq

/-- Typed checks. The error and the result of an imported check are distinct
kinds so a question mark can only propagate a compatible diagnostic. -/
inductive Check (L : Language) (err result : L.Kind) : L.Scope → Type where
  /-- Explicit failure. -/
  | raise {Γ} (error : Term L Γ err) : Check L err result Γ
  /-- Invoke an imported check and propagate its result. -/
  | attempt {Γ} (call : Term L Γ result) : Check L err result Γ
  /-- Lexically scoped initializer. -/
  | bind {Γ k} (name : String) (note : Annotation) (value : Term L Γ k)
      (tail : Check L err result ((name, k) :: Γ)) : Check L err result Γ
  /-- A conditional without an else clause. -/
  | whenTrue {Γ} (test : Term L Γ L.truth) (body : Check L err result Γ) : Check L err result Γ
  /-- The right side of a conjunction and its branch both see the pattern
  bindings. The pattern subject is not read when the left side fails. -/
  | whenMatch {Γ Δ k} (before : Term L Γ L.truth) (subject : Term L Γ k)
      (pat : L.Pattern k Δ) (after : Term L (Δ ++ Γ) L.truth)
      (body : Check L err result (Δ ++ Γ)) : Check L err result Γ
  /-- Only successful validation proceeds to the next instruction. -/
  | seq {Γ} (first rest : Check L err result Γ) : Check L err result Γ

variable {L : Language} {err result : L.Kind} {Γ : L.Scope}

namespace Check

/-- Reconstruct the checked syntax, including the failure and propagation sites. -/
def erase {Γ : L.Scope} : Check L err result Γ → Surface.Expr
  | .raise e => .raise e.erase
  | .attempt e => .propagate e.erase
  | @Check.bind _ _ _ _ k name note x tail => .bind name (note.apply (L.spell k)) x.erase tail.erase
  | .whenTrue test body => .branch test.erase body.erase .skip
  | .whenMatch a x p b body =>
    .branch (.binary .and (.binary .and a.erase (.isTag x.erase (L.pattern p))) b.erase)
      body.erase .skip
  | .seq first rest => .sequence first.erase rest.erase

/-- Evaluate in order. No later condition is observed after a failure. -/
def run (M : Meaning L) (outcome : M.Value result → Verdict (M.Value err)) :
    {Δ : L.Scope} → Check L err result Δ → M.Env Δ → Option (Verdict (M.Value err))
  | _, .raise e, env => do return .failed (← e.eval M env)
  | _, .attempt e, env => outcome <$> e.eval M env
  | _, .bind _ _ x tail, env => do tail.run M outcome ((← x.eval M env), env)
  | _, .whenTrue test body, env => do
    if M.test (← test.eval M env) then body.run M outcome env else return .passed
  | _, .whenMatch a x p b body, env => do
    if !M.test (← a.eval M env) then return .passed
    let some locals := M.select p (← x.eval M env) | return .passed
    let localsEnv := prepend locals env
    if M.test (← b.eval M localsEnv) then body.run M outcome localsEnv else return .passed
  | _, .seq first rest, env => do
    match ← first.run M outcome env with
    | .failed e => return .failed e
    | .passed => rest.run M outcome env

/-- Standalone declaration with one declared failure type and no return value. -/
def declare (q : Check L err result Γ) (vis : Surface.Visibility) (name : String) :
    Surface.Function :=
  ⟨vis, name, Γ.map (fun p => (p.1, L.spell p.2)), .unit, .fails (L.spell err) [] q.erase⟩

/-- Check an expression excerpt before running it. -/
def checked (q : Check L err result Γ) (text : String) (M : Meaning L)
    (outcome : M.Value result → Verdict (M.Value err)) (args : M.Env Γ) :=
  if Surface.parseExpr text = some q.erase then q.run M outcome args else none

/-- Check the entire declaration before invoking a validation helper. -/
def checkedDecl (q : Check L err result Γ) (vis : Surface.Visibility) (name text : String)
    (M : Meaning L) (outcome : M.Value result → Verdict (M.Value err)) (args : M.Env Γ) :=
  if Surface.parse text = some (q.declare vis name) then q.run M outcome args else none

end Check
end Blood.Prove.Source.Typed
