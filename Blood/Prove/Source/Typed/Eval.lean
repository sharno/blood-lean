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
  | .call f args => match L.recordHead f with
    | none => .call (.var (L.name f)) args.erase
    | some head => .record head args.fields
  | .both a b => .binary .and a.erase b.erase
  | .either a b => .binary .or a.erase b.erase
  | .choose test yes no => .branch test.erase yes.erase no.erase
  | @Term.bind _ _ a _ name note init body =>
    .bind name (note.apply (L.spell a)) init.erase body.erase
  | .isTag x p => .isTag x.erase (L.pattern p)
  | .ifLet x p yes no => .branch (.isTag x.erase (L.pattern p)) yes.erase no.erase
  | .casesOf x arms => .casesOf x.erase arms.erase
  | .first name lo hi test value fallback =>
    .loopElse (.rangeLoop name none lo.erase hi.erase
      (.branch test.erase (.breakWith value.erase) .skip)) fallback.erase
  | .rangeMap name _ lo hi item => .rangeMap name lo.erase hi.erase item.erase
  | .any name _ xs test =>
    .call (.field xs.erase "any") (.cons (.lambda name test.erase) .nil)

/-- Keep bindings in declaration order. -/
def Choices.erase {Γ : L.Scope} {k t : L.Kind} : Choices L Γ k t → Surface.Arms
  | .nil => .nil
  | .cons p body rest => .cons (L.pattern p) body.erase rest.erase
  | .guarded p test body rest => .guarded (L.pattern p) test.erase body.erase rest.erase

/-- Preserve argument order in the rendered call. -/
def Actuals.erase {Γ Δ : L.Scope} : Actuals L Γ Δ → Surface.Args
  | .nil => .nil
  | .cons arg rest => .cons arg.erase rest.erase

/-- Field names are taken from the typed constructor signature. -/
def Actuals.fields {Γ Δ : L.Scope} : Actuals L Γ Δ → Surface.Fields
  | .nil => .nil
  | @Actuals.cons _ _ name _ _ arg rest => .cons name arg.erase rest.fields
end

/-- Execute a range up to the first successful test. An invalid access
inside the predicate propagates failure instead of choosing the fallback. -/
def firstIndex (test : Nat → Option Bool) : Nat → Nat → Option (Option Nat)
  | _, 0 => some none
  | start, n+1 => do
    if ← test start then return some start
    firstIndex test (start+1) n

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
  | _, _, .first _ lo hi test value fallback, env => do
    let start := M.bound (← lo.eval M env)
    let stop := M.bound (← hi.eval M env)
    let atIndex := fun i => (M.index i, env)
    match ← firstIndex (fun i => (test.eval M (atIndex i)).map M.test) start (stop - start) with
    | none => fallback.eval M env
    | some i => value.eval M (atIndex i)
  | _, _, .rangeMap _ kind lo hi item, env => do
    let start := M.bound (← lo.eval M env)
    let stop := M.bound (← hi.eval M env)
    let xs ← (List.range (stop - start)).mapM fun i => item.eval M (M.index (start + i), env)
    return M.collect kind xs
  | _, _, .any _ kind xs test, env => do
    let values := M.elements kind (← xs.eval M env)
    let found ← values.anyM fun x => (test.eval M (x, env)).map M.test
    return M.boolean found

/-- Pattern mismatch continues the match. A failed selected branch does
not fall through and a missing branch produces no result. -/
def Choices.eval (M : Meaning L) : {Γ : L.Scope} → {k t : L.Kind} →
    Choices L Γ k t → M.Value k → M.Env Γ → Option (M.Value t)
  | _, _, _, .nil, _, _ => none
  | _, _, _, .cons p body rest, value, env =>
    match M.select p value with
    | some args => body.eval M (prepend args env)
    | none => rest.eval M value env
  | _, _, _, .guarded p test body rest, value, env => do
    match M.select p value with
    | none => rest.eval M value env
    | some args =>
      let scope := prepend args env
      if M.test (← test.eval M scope) then body.eval M scope else rest.eval M value env

/-- Failure in any operand prevents entry into the callee. -/
def Actuals.eval (M : Meaning L) : {Γ Δ : L.Scope} →
    Actuals L Γ Δ → M.Env Γ → Option (M.Env Δ)
  | _, _, .nil, _ => some ()
  | _, _, .cons arg rest, env => do
    let x ← arg.eval M env
    return (x, ← rest.eval M env)
end

end Blood.Prove.Source.Typed
