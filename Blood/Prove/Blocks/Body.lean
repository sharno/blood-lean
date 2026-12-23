import Blood.Prove.Blocks.Effect

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

/-- A function body has a unique result type. Only the broadest scope
survives a return, so local bindings cannot leak into the caller. -/
inductive Body (r : Ty) : Context → Type where
  /-- Final expression. -/
  | value {Γ} (result : Term Γ r) : Body r Γ
  /-- Early return without running any remaining effects. -/
  | early {Γ} (cond : Term Γ .bool) (result : Term Γ r) (tail : Body r Γ) : Body r Γ
  /-- A statement with a continuation. -/
  | perform {Γ} (act : Effect Γ) (tail : Body r Γ) : Body r Γ
  /-- Declaration with a type annotation equal to the initializer type. -/
  | bind {Γ t} (name : String) (x : Term Γ t)
      (tail : Body r ((name, t) :: Γ)) : Body r Γ
  /-- The one-stamp allocator mutates the receiver and returns the mark. -/
  | reserve {Γ n} (name : String) (sc : Ref n .scratch Γ) (len : Term Γ .size)
      (tail : Body r ((name, .word) :: Γ)) : Body r Γ

/-- Return both the result and the state of the parameters at exit. -/
def Body.run {Γ : Context} {r : Ty} (ops : Ops) (budget : Nat) :
    Body r Γ → Env Γ → Option (r.Value × Env Γ)
  | .value e, env => do return (← e.eval env, env)
  | .early test result tail, env => do
    if ← test.eval env then return (← result.eval env, env)
    tail.run ops budget env
  | .perform effect tail, env => do
    tail.run ops budget (← effect.run ops budget env)
  | .bind _ x tail, env => do
    let (v, _, after) ← tail.run ops budget (← x.eval env, env)
    return (v, after)
  | .reserve _ sc x tail, env => do
    let scratch := sc.get env
    let (mark, stamps) := ops.reserve scratch.stamps (← x.eval env)
    let updated := sc.set { scratch with stamps } env
    let (v, _, after) ← tail.run ops budget (mark, updated)
    return (v, after)

/-- No local assignment or early return is erased by this translation. -/
def Body.erase {Γ : Context} {r : Ty} : Body r Γ → Surface.Expr
  | .value e => e.erase
  | .early c x tail => .early c.erase x.erase tail.erase
  | .perform act tail => .sequence act.erase tail.erase
  | @bind _ _ t name init tail => .bind name (some t.syntaxOf) init.erase tail.erase
  | .reserve name sc len tail =>
    let alloc := method (.field (variableExpr sc) "dom_stamp") "alloc"
      [len.erase, .number "1", .var "DENSE_DIFF_LIMIT"]
    .bind name none alloc tail.erase

/-- Check a complete public declaration against a typed source body. -/
def Body.declaration {Γ : Context} {r : Ty} (name : String) (body : Body r Γ) :=
  header .pub name Γ r body.erase

end Blood.Prove.Blocks
