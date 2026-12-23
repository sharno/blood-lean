import Blood.Prove.Source.Typed.Language

namespace Blood.Prove.Source.Typed
open Blood.Surface (Ty)

variable {L : Language}

mutual
/-- Reconstruct the parsed expression without performing any evaluation. -/
def Term.erase {Γ : L.Scope} {k : L.Kind} : Term L Γ k → Surface.Expr
  | @Term.var _ _ n _ _ => .var n
  | .lit v => L.constant v
  | .one op x => L.unary op x.erase
  | .two op x y => L.binary op x.erase y.erase
  | .call f args => .call (.var (L.name f)) args.erase
  | .both a b => .binary .and a.erase b.erase
  | .either a b => .binary .or a.erase b.erase
  | .choose test yes no => .branch test.erase yes.erase no.erase
  | @Term.bind _ _ a _ name note init body =>
    .bind name (note.apply (L.spell a)) init.erase body.erase
  | .isTag x p => .isTag x.erase (L.pattern p)
  | .ifLet x p yes no => .branch (.isTag x.erase (L.pattern p)) yes.erase no.erase
  | .casesOf x arms => .casesOf x.erase arms.erase

/-- Keep bindings in declaration order. -/
def Choices.erase {Γ : L.Scope} {k t : L.Kind} : Choices L Γ k t → Surface.Arms
  | .nil => .nil
  | .cons p body rest => .cons (L.pattern p) body.erase rest.erase

/-- Preserve argument order in the rendered call. -/
def Actuals.erase {Γ Δ : L.Scope} : Actuals L Γ Δ → Surface.Args
  | .nil => .nil
  | .cons arg rest => .cons arg.erase rest.erase
end

mutual
/-- A failed lookup, operand, call or selected arm aborts evaluation.
Short-circuiting forms do not evaluate skipped operands. -/
def Term.eval (M : Meaning L) : {Γ : L.Scope} → {k : L.Kind} →
    Term L Γ k → M.Env Γ → Option (M.Value k)
  | _, _, .var ref, env => some (ref.get env)
  | _, _, .lit v, _ => some (M.constant v)
  | _, _, .one op x, env => do M.unary op (← x.eval M env)
  | _, _, .two op x y, env => do M.binary op (← x.eval M env) (← y.eval M env)
  | _, _, .call f args, env => do M.invoke f (← args.eval M env)
  | _, _, .both x y, env => do
    let left ← x.eval M env
    if M.test left then y.eval M env else return left
  | _, _, .either x y, env => do
    let left ← x.eval M env
    if M.test left then return left else y.eval M env
  | _, _, .choose test yes no, env => do
    if M.test (← test.eval M env) then yes.eval M env else no.eval M env
  | _, _, .bind _ _ init body, env => do
    body.eval M ((← init.eval M env), env)
  | _, _, .isTag x p, env => do return M.boolean (M.select p (← x.eval M env)).isSome
  | _, _, .ifLet x p yes no, env => do
    match M.select p (← x.eval M env) with
    | none => no.eval M env
    | some args => yes.eval M (prepend args env)
  | _, _, .casesOf x arms, env => do arms.eval M (← x.eval M env) env

/-- Pattern mismatch continues the match. A failed selected branch does
not fall through and a missing branch produces no result. -/
def Choices.eval (M : Meaning L) : {Γ : L.Scope} → {k t : L.Kind} →
    Choices L Γ k t → M.Value k → M.Env Γ → Option (M.Value t)
  | _, _, _, .nil, _, _ => none
  | _, _, _, .cons p body rest, value, env =>
    match M.select p value with
    | some args => body.eval M (prepend args env)
    | none => rest.eval M value env

/-- Failure in any operand prevents entry into the callee. -/
def Actuals.eval (M : Meaning L) : {Γ Δ : L.Scope} →
    Actuals L Γ Δ → M.Env Γ → Option (M.Env Δ)
  | _, _, .nil, _ => some ()
  | _, _, .cons arg rest, env => do
    let x ← arg.eval M env
    return (x, ← rest.eval M env)
end

end Blood.Prove.Source.Typed
