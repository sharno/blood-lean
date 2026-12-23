import Blood.Prove.Blocks.Body
import Blood.Surface.Parse

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

/-- A candidate body supplies its own signature, every binding and
all executed operations. Reject unless they agree with the whole input
function, including its name, declared argument modes and body. -/
def Body.checked {Γ : Context} {r : Ty} (name : String) (text : String) (body : Body r Γ)
    (ops : Ops) (fuel : Nat) (env : Env Γ) : Option (r.Value × Env Γ) :=
  if Surface.parse text = some (body.declaration name) then body.run ops fuel env else none

variable {Γ : Context} {r : Ty} {body : Body r Γ} {text name : String}
  {ops : Ops} {fuel : Nat} {env : Env Γ} {out : r.Value × Env Γ}

theorem Body.checked_iff :
    body.checked name text ops fuel env = some out ↔
      Surface.parse text = some (body.declaration name) ∧ body.run ops fuel env = some out := by
  unfold checked
  split <;> simp_all

theorem Body.checked_eq (matchesSource : Surface.parse text = some (body.declaration name)) :
    body.checked name text ops fuel env = body.run ops fuel env :=
  ite_eq_left matchesSource

end Blood.Prove.Blocks
