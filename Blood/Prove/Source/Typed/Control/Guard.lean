import Blood.Prove.Source.Typed.Eval

/-! Short-circuit conditions that can bind a pattern. A failed match
selects the else arm. A failed evaluation has no execution. -/
namespace Blood.Prove.Source.Typed.Control

/-- A successful guard extends the lexical scope of the then arm. -/
inductive Guard (L : Language) (Γ : L.Scope) : L.Scope → Type where
  /-- A pattern introduces exactly its named fields. -/
  | matchTag {a Δ} (subject : Term L Γ a) (pat : L.Pattern a Δ) : Guard L Γ Δ
  /-- A false prefix avoids evaluating the subject. -/
  | before {Δ} (test : Term L Γ L.truth) (tail : Guard L Γ Δ) : Guard L Γ Δ
  /-- A failed match avoids a test that uses the pattern bindings. -/
  | after {Δ} (guard : Guard L Γ Δ) (test : Term L (Δ ++ Γ) L.truth) : Guard L Γ Δ

namespace Guard
variable {L : Language} {Γ Δ : L.Scope}

/-- Keep the original grouping of the conjunctions. -/
def erase : Guard L Γ Δ → Surface.Expr
  | .matchTag x p => .isTag x.erase (L.pattern p)
  | .before test tail => .binary .and test.erase tail.erase
  | .after head test => .binary .and head.erase test.erase

/-- The inner option carries the successful bindings. -/
def eval (M : Meaning L) (env : M.Env Γ) : Guard L Γ Δ → Option (Option (M.Env Δ))
  | .matchTag x p => do return M.select p (← x.eval M env)
  | .before test tail => do
    if M.test (← test.eval M env) then tail.eval M env else return none
  | .after head test => do
    let some locals ← head.eval M env | return none
    if M.test (← test.eval M (prepend locals env)) then return some locals else return none

end Guard
end Blood.Prove.Source.Typed.Control
