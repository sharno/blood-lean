import Blood.Prove.Source.Expr

namespace Blood.Prove.Source
open Witness

/-- Rendering style of a local. Both constructors use the type of the
initializer, so an explicit annotation can never disagree with it. -/
inductive Binding where
  /-- Type inferred from the expression. -/
  | inferred
  /-- Write the type in the source. -/
  | annotated

/-- A local introduced by an error arm has the name of the punned field. -/
abbrev Position (Γ : Context) : Context := ("at", .u64) :: Γ

/-- Statements with an explicit lexical continuation. Functions and
early returns have a common result type, independent of local bindings. -/
inductive Block (r : Ty) : Context → Type where
  /-- Fall through at the end of a loop body. -/
  | next {Γ} : Block r Γ
  /-- Tail expression. -/
  | value {Γ} (e : Expr Γ r) : Block r Γ
  /-- Explicit return, including inside a loop. -/
  | exit {Γ} (e : Expr Γ r) : Block r Γ
  /-- Local initializer. -/
  | letVar {Γ t} (style : Binding) (name : String) (e : Expr Γ t)
      (rest : Block r ((name, t) :: Γ)) : Block r Γ
  /-- Refutable binding with a returning else arm. -/
  | someElse {Γ} (name : String) (x : Expr Γ .checked) (fail : Expr Γ r)
      (rest : Block r ((name, .i64) :: Γ)) : Block r Γ
  /-- Assign a resolved local. -/
  | assign {Γ n t} (ref : Ref n t Γ) (x : Expr Γ t) (rest : Block r Γ) : Block r Γ
  /-- A statement conditional followed by the rest of the block. -/
  | when {Γ} (cond : Expr Γ .bool) (body rest : Block r Γ) : Block r Γ
  /-- Tail conditional with two branches. -/
  | branch {Γ} (cond : Expr Γ .bool) (yes no : Block r Γ) : Block r Γ
  /-- The half-open range `0u64..end`, evaluating the endpoint once. -/
  | range {Γ} (name : String) (bound : Expr Γ .u64)
      (body : Block r ((name, .u64) :: Γ)) (rest : Block r Γ) : Block r Γ
  /-- Match a success, two named rejection cases and a catch-all.
  Each arm can access only the pattern bindings it introduces. -/
  | inspect {Γ} (v : Expr Γ .verdict)
      (success : Expr (("steps", .u64) :: ("sum", .i64) :: Γ) r)
      (err₁ : Error) (first : Expr (Position Γ) r)
      (err₂ : Error) (second : Expr (Position Γ) r)
      (other : Expr (("other", .verdict) :: Γ) r) : Block r Γ

/-- Resolve the left side of an assignment in the current lexical scope. -/
abbrev put (name : String) {Γ : Context} {r t : Ty} (x : Expr Γ t) (rest : Block r Γ)
    (found : (resolve name t Γ).isSome = true := by decide) : Block r Γ :=
  .assign ((resolve name t Γ).get found) x rest

/-- Normal continuation or an early exit. The failed execution case is
represented separately by Option.none. -/
inductive Control (r : Ty) (Γ : Context) where
  /-- Return to the function caller. -/
  | answer (v : r.Val)
  /-- Continue with the updated locals. -/
  | more (env : Env Γ)

variable {Γ : Context} {r : Ty}

/-- Pop a local on fallthrough. Early returns skip the continuation. -/
def dropLocal {n : String} {t : Ty} :
    Control r ((n, t) :: Γ) → Control r Γ
  | .answer v => .answer v
  | .more env => .more env.2

/-- Run a continuation only after normal completion. -/
def resume (next : Env Γ → Option (Control r Γ)) :
    Control r Γ → Option (Control r Γ)
  | .answer v => some (.answer v)
  | .more env => next env

/-- Range iteration. The loop body can update surrounding locals and
return from the enclosing function. The index is rebound each time. -/
def iterate (body : Nat → Env Γ → Option (Control r Γ)) (start : Nat) (env : Env Γ) :
    Nat → Option (Control r Γ)
  | 0 => some (.more env)
  | fuel + 1 => (body start env).bind (resume (fun state => iterate body (start+1) state fuel))

/-- Execute typed statements, preserving an early return through every
local scope and loop. -/
def Block.run {Γ : Context} (calls : Calls) (env : Env Γ) :
    Block r Γ → Option (Control r Γ)
  | .next => some (.more env)
  | .value e | .exit e => (e.eval calls env).map .answer
  | .letVar _ _ e rest => do
    let v ← e.eval calls env
    return dropLocal (← rest.run calls (v, env))
  | .someElse _ e failure rest => do
    match ← e.eval calls env with
    | none => (failure.eval calls env).map .answer
    | some v => return dropLocal (← rest.run calls (v, env))
  | .assign ref e rest => do rest.run calls (ref.set (← e.eval calls env) env)
  | .when cond body rest => do
    if ← cond.eval calls env then
      (body.run calls env).bind (resume (fun s => rest.run calls s))
    else rest.run calls env
  | .branch cond yes no => do
    if ← cond.eval calls env then yes.run calls env else no.run calls env
  | .range _ bound body rest => do
    let endPos ← bound.eval calls env
    let step := fun i state => (body.run calls (i, state)).map dropLocal
    (iterate step 0 env endPos).bind (resume (fun state => rest.run calls state))
  | .inspect v ok err₁ first err₂ second other => do
    match ← v.eval calls env with
    | .valid total n => (ok.eval calls (n, total, env)).map .answer
    | .reject err pos =>
      if err = err₁ then (first.eval calls (pos, env)).map .answer
      else if err = err₂ then (second.eval calls (pos, env)).map .answer
      else (other.eval calls (.reject err pos, env)).map .answer

/-- An execution without a function result is stuck. -/
def Block.eval (b : Block r Γ) (calls : Calls) (env : Env Γ) : Option r.Val := do
  match ← b.run calls env with
  | .answer v => some v
  | .more _ => none

end Blood.Prove.Source
