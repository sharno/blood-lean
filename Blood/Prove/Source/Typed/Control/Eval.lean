import Blood.Prove.Source.Typed.Control.Statement

namespace Blood.Prove.Source.Typed.Control

variable {L : Language} {A : Actions L} {r : Option L.Kind}

/-- Interpret a value at its proved result type. -/
def inject {k : L.Kind} (M : Runtime A) (typed : r = some k) (x : M.Value k) :
    Output M.Value r :=
  typed.symm ▸ (show Output M.Value (some k) from x)

/-- Leave a pattern scope while keeping updates to enclosing locals. -/
def dropBindings {K : Type} {V : K → Type} {Γ : List (String × K)} :
    (Δ : List (String × K)) → Environment V (Δ ++ Γ) → Environment V Γ
  | [], env => env
  | _ :: rest, env => dropBindings rest env.2

mutual

/-- A failed operand, failed call or exhausted budget never falls
through. The budget bounds each loop separately. A range captures its
bounds and a break value cannot escape the range that consumes it. -/
def Stmt.run (M : Runtime A) (fuel : Nat) {Γ : L.Scope} :
    Stmt A r Γ → M.Env Γ → Option (Exit (Output M.Value r) × M.Env Γ)
  | .skip, env => some (.normal, env)
  | .requires test body, env => do
    if M.test (← test.eval M.toMeaning env) then body.run M fuel env else none
  | .result h x, env | .exitValue h x, env => do return (.returned (inject M h (← x.eval M.toMeaning env)), env)
  | .resultEffect h op, env => do
    let (value, post) ← M.act op env
    return (.returned (inject M h value), post)
  | .early h test x tail, env => do
    if M.test (← test.eval M.toMeaning env) then
      return (.returned (inject M h (← x.eval M.toMeaning env)), env)
    tail.run M fuel env
  | .earlyLet h x p value tail, env => do
    match M.select p (← x.eval M.toMeaning env) with
    | some args => return (.returned (inject M h (← value.eval M.toMeaning (prepend args env))), env)
    | none => tail.run M fuel env
  | @Stmt.earlyEffect _ _ _ _ _ _ Δ h x p op tail, env => do
    match M.select p (← x.eval M.toMeaning env) with
    | some args =>
      let (value, post) ← M.act op (prepend args env)
      return (.returned (inject M h value), dropBindings Δ post)
    | none => tail.run M fuel env
  | .leave h, env => some (.returned (h.symm ▸ (show Output M.Value none from ())), env)
  | .leaveIf h test tail, env => do
    if M.test (← test.eval M.toMeaning env) then
      return (.returned (h.symm ▸ (show Output M.Value none from ())), env)
    tail.run M fuel env
  | .discardOrBreak op, env => do
    let (present, post) ← M.act op env
    return (if M.test present then .normal else .stop, post)
  | .next, env => some (.skip, env)
  | .recur i, env => do return (.recur (M.bound (← i.eval M.toMeaning env)), env)
  | .indexed _ _ _ start body, env => do
    let initial := M.bound (← start.eval M.toMeaning env)
    repeatIndex (fun i s => unbind (body.run M fuel (M.index i, s))) fuel initial env
  | .stop, env => some (.stop, env)
  | .yieldValue h x, env => do return (.yielded (inject M h (← x.eval M.toMeaning env)), env)
  | .bindLoop h _ _ loopBody tail, env => do
    match ← repeatValue (loopBody.run M fuel) fuel env with
    | (.yielded x, post) =>
      let value : Output M.Value (some _) := h ▸ x
      unbind (tail.run M fuel (value, post))
    | (.returned x, post) => return (.returned x, post)
    | (.normal, _) | (.skip, _) | (.stop, _) | (.recur _, _) => none
  | .loopResult _ loopBody, env => do
    match ← repeatValue (loopBody.run M fuel) fuel env with
    | (.yielded x, post) | (.returned x, post) => return (.returned x, post)
    | (.normal, _) | (.skip, _) | (.stop, _) | (.recur _, _) => none
  | .bind _ _ value tail, env => do
    let x ← value.eval M.toMeaning env
    unbind (tail.run M fuel (x, env))
  | .bindPair _ _ value pattern _ tail, env => do
    let (left, right, ()) ← M.select pattern (← value.eval M.toMeaning env)
    unbind (unbind (tail.run M fuel (left, right, env)))
  | .bindOrReturn _ _ h wrap value fallback tail, env
  | .unpack _ h wrap value fallback tail, env => do
    match M.payload wrap (← value.eval M.toMeaning env) with
    | none => return (.returned (inject M h (← fallback.eval M.toMeaning env)), env)
    | some x => unbind (tail.run M fuel (x, env))
  | .effect _ _ op tail, env => do
    let (value, post) ← M.act op env
    unbind (tail.run M fuel (value, post))
  | .act op, env => do
    let (_, post) ← M.act op env
    return (.normal, post)
  | .assign dst value, env => do
    return (.normal, dst.set (← value.eval M.toMeaning env) env)
  | .assignOrReturn h dst wrap value fallback, env => do
    match M.payload wrap (← value.eval M.toMeaning env) with
    | none => return (.returned (inject M h (← fallback.eval M.toMeaning env)), env)
    | some x => return (.normal, dst.set x env)
  | .assignOrBreak dst wrap value, env => do
    match M.payload wrap (← value.eval M.toMeaning env) with
    | none => return (.stop, env)
    | some x => return (.normal, dst.set x env)
  | .assignOrYield h dst wrap value fallback, env => do
    match M.payload wrap (← value.eval M.toMeaning env) with
    | none => return (.yielded (inject M h (← fallback.eval M.toMeaning env)), env)
    | some x => return (.normal, dst.set x env)
  | .seq first rest, env =>
    thenDo (first.run M fuel env) (rest.run M fuel)
  | .branch test yes no, env => do
    if M.test (← test.eval M.toMeaning env) then yes.run M fuel env else no.run M fuel env
  | .whenTrue test body, env => do
    if M.test (← test.eval M.toMeaning env) then body.run M fuel env else return (.normal, env)
  | .whenEffect test body, env => do
    let (yes, post) ← M.act test env
    if M.test yes then body.run M fuel post else return (.normal, post)
  | @Stmt.branchLet _ _ _ _ _ Δ x p yes no, env => do
    match M.select p (← x.eval M.toMeaning env) with
    | none => no.run M fuel env
    | some locals =>
      (yes.run M fuel (prepend locals env)).map fun (flag, post) =>
        (flag, dropBindings Δ post)
  | @Stmt.guarded _ _ _ _ Δ test yes no, env => do
    match ← test.eval M.toMeaning env with
    | none => no.run M fuel env
    | some locals =>
      (yes.run M fuel (prepend locals env)).map fun (flag, post) =>
        (flag, dropBindings Δ post)
  | @Stmt.whenLet _ _ _ _ _ Δ x p body, env => do
    match M.select p (← x.eval M.toMeaning env) with
    | none => return (.normal, env)
    | some locals =>
      (body.run M fuel (prepend locals env)).map fun (flag, post) =>
        (flag, dropBindings Δ post)
  | .whileLoop test body, env =>
    repeatWhile (fun s => (test.eval M.toMeaning s).map M.test) (body.run M fuel) fuel env
  | @Stmt.whileMatch _ _ _ _ _ Δ x pat body, env =>
    repeatMatch (fun s => (x.eval M.toMeaning s).map (M.select pat))
      (fun locals s => (body.run M fuel (prepend locals s)).map fun (flag, post) =>
        (flag, dropBindings Δ post)) fuel env
  | .forever body, env => repeatWhile (fun _ => some true) (body.run M fuel) fuel env
  | .matchOn subject arms, env => do
    arms.run M fuel (← subject.eval M.toMeaning env) env
  | .each _ elements xs body, env => do
    let values := M.items elements (← xs.eval M.toMeaning env)
    forList (fun x s => unbind (body.run M fuel (x, s))) values env
  | .range _ _ lo hi body, env => do
    let start := M.bound (← lo.eval M.toMeaning env)
    let stop := M.bound (← hi.eval M.toMeaning env)
    forRange (fun i s => unbind (body.run M fuel (M.index i, s))) start (stop - start) env
  | .bindRange h _ _ _ _ lo hi body fallback tail, env => do
    let start := M.bound (← lo.eval M.toMeaning env)
    let stop := M.bound (← hi.eval M.toMeaning env)
    let otherwise := fun s => (fallback.eval M.toMeaning s).map (inject M h)
    match ← rangeValue (fun i s => unbind (body.run M fuel (M.index i, s)))
        otherwise start (stop - start) env with
    | (.yielded x, post) =>
      let value : Output M.Value (some _) := h ▸ x
      unbind (tail.run M fuel (value, post))
    | (.returned x, post) => return (.returned x, post)
    | (.normal, _) | (.skip, _) | (.stop, _) | (.recur _, _) => none
  | .find _ _ lo hi test value fallback tail, env => do
    let start := M.bound (← lo.eval M.toMeaning env)
    let stop := M.bound (← hi.eval M.toMeaning env)
    let action ← iterate (fun i => do
      if M.test (← test.eval M.toMeaning (M.index i, env)) then
        return .leave (← value.eval M.toMeaning (M.index i, env))
      return .next) start (stop - start)
    let x ← match action with
      | .next => fallback.eval M.toMeaning env
      | .leave x => some x
    unbind (tail.run M fuel (x, env))

/-- A pattern mismatch tries the next branch. An error in the chosen
branch propagates immediately. -/
def Alternatives.run (M : Runtime A) (fuel : Nat) {Γ : L.Scope} {k : L.Kind} :
    Alternatives A r Γ k → M.Value k → M.Env Γ → Option (Exit (Output M.Value r) × M.Env Γ)
  | .nil, _, _ => none
  | @Alternatives.cons _ _ _ _ _ Δ pat body rest, value, env =>
    match M.select pat value with
    | none => rest.run M fuel value env
    | some locals =>
      (body.run M fuel (prepend locals env)).map fun (flag, post) =>
        (flag, dropBindings Δ post)
end

/-- Passing modes do not change the underlying value type. -/
inductive Passing where
  /-- Ordinary argument. -/
  | value
  /-- Mutable borrow. -/
  | mutable
  /-- Consumed by the callee. -/
  | moving

/-- Preserve each mode in the declaration checked against Blood. -/
def Passing.apply : Passing → Surface.Ty → Surface.Ty
  | .value => id
  | .mutable => .mutable
  | .moving => .moving

/-- A routine with explicit parameter modes and a typed statement body.
An ordinary query exposes the result alone. For procedures, proofs
can additionally observe updates in the parameter environment. -/
structure Routine (A : Actions L) (Γ : L.Scope) (r : Option L.Kind) where
  /-- Export status. -/
  visibility : Surface.Visibility
  /-- Exact function name. -/
  name : String
  /-- Source parameter modes, in declaration order. -/
  passing : String → Passing := fun _ => .value
  /-- Executable body. -/
  body : Stmt A r Γ

variable {Γ : L.Scope}

/-- Compare the whole declaration, including parameter names. -/
def Routine.erase (fn : Routine A Γ r) : Surface.Function :=
  ⟨fn.visibility, fn.name, Γ.map (fun p => (p.1, (fn.passing p.1).apply (L.spell p.2))),
    (r.map L.spell).getD .unit, fn.body.erase⟩

/-- A non-unit query must have returned an actual result. -/
def Routine.run {k : L.Kind} (fn : Routine A Γ (some k)) (M : Runtime A)
    (fuel : Nat) (env : M.Env Γ) : Option (M.Value k) := do
  let (.returned x, _) ← fn.body.run M fuel env | none
  return x

/-- Return both the result and the updated parameters. This is needed
when the caller observes a mutable argument as well as the answer. -/
def Routine.runMut {k : L.Kind} (fn : Routine A Γ (some k)) (M : Runtime A)
    (fuel : Nat) (env : M.Env Γ) : Option (M.Value k × M.Env Γ) := do
  let (.returned x, final) ← fn.body.run M fuel env | none
  return (x, final)

theorem Routine.runMut_result {k : L.Kind} (fn : Routine A Γ (some k)) (M : Runtime A)
    (fuel : Nat) (env : M.Env Γ) :
    (fn.runMut M fuel env).map Prod.fst = fn.run M fuel env := by
  unfold runMut run
  cases fn.body.run M fuel env with
  | none => rfl
  | some pair => obtain ⟨flag, _⟩ := pair; cases flag <;> rfl

/-- The same source check for a function whose caller uses both outputs. -/
def Routine.checkedMut {k : L.Kind} (fn : Routine A Γ (some k)) (text : String) (M : Runtime A)
    (fuel : Nat) (env : M.Env Γ) : Option (M.Value k × M.Env Γ) :=
  if Surface.parse text = some fn.erase then fn.runMut M fuel env else none

theorem Routine.checkedMut_eq {k : L.Kind} {fn : Routine A Γ (some k)} {text : String}
    {M : Runtime A} {fuel : Nat} {env : M.Env Γ} (ok : Surface.parse text = some fn.erase) :
    fn.checkedMut text M fuel env = fn.runMut M fuel env := ite_eq_left ok

/-- Execute only a source-checked function. -/
def Routine.checked {k : L.Kind} (fn : Routine A Γ (some k)) (text : String) (M : Runtime A)
    (fuel : Nat) (env : M.Env Γ) : Option (M.Value k) :=
  if Surface.parse text = some fn.erase then fn.run M fuel env else none

theorem Routine.checked_eq {k : L.Kind} {fn : Routine A Γ (some k)} {text : String}
    {M : Runtime A} {fuel : Nat} {env : M.Env Γ} (ok : Surface.parse text = some fn.erase) :
    fn.checked text M fuel env = fn.run M fuel env := ite_eq_left ok

/-- Only fallthrough and explicit return complete a procedure. A
stray break or continue cannot produce a successful state. -/
def Routine.exec (fn : Routine A Γ none) (M : Runtime A) (fuel : Nat) (env : M.Env Γ) :
    Option (M.Env Γ) := do
  match ← fn.body.run M fuel env with
  | (.normal, post) | (.returned (), post) => return post
  | (.skip, _) | (.stop, _) | (.yielded _, _) | (.recur _, _) => none

/-- Run a procedure only after checking all source tokens via the parser. -/
def Routine.execute (fn : Routine A Γ none) (text : String) (M : Runtime A)
    (fuel : Nat) (env : M.Env Γ) : Option (M.Env Γ) :=
  if Surface.parse text = some fn.erase then fn.exec M fuel env else none

theorem Routine.execute_eq {fn : Routine A Γ none} {text : String}
    {M : Runtime A} {fuel : Nat} {env : M.Env Γ} (ok : Surface.parse text = some fn.erase) :
    fn.execute text M fuel env = fn.exec M fuel env := ite_eq_left ok

end Blood.Prove.Source.Typed.Control
