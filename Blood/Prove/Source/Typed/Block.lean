import Blood.Prove.Source.Typed.Eval
import Blood.Surface.Parse

namespace Blood.Prove.Source.Typed
open Blood.Surface (Ty)

/-- An iteration can finish normally, or leave the entire function. -/
inductive Iteration (α : Type) where
  /-- Advance the index and run the next iteration. -/
  | next
  /-- Exit immediately with the function's result. -/
  | leave (value : α)
deriving DecidableEq

/-- A regular body always yields a result. Inside a range loop it can
also request another iteration. -/
inductive Context where
  /-- A value is required at the end. -/
  | function
  /-- Continue and return are both in scope. -/
  | iteration

/-- The type of a block's result depends on its enclosing context. -/
abbrev Context.Output (α : Type) : Context → Type
  | .function => α
  | .iteration => Iteration α

/-- Return from either context, preserving a return through nested loops. -/
def Context.leave {α : Type} (c : Context) (v : α) : c.Output α :=
  match c with
  | .function => v
  | .iteration => .leave v

/-- Execute count consecutive iterations with checked operands and
early return. The offset is mathematical, with index conversion at
each use under the given upper bound. -/
def iterate {α : Type} (step : Nat → Option (Iteration α)) :
    Nat → Nat → Option (Iteration α)
  | _, 0 => some .next
  | start, count + 1 => do
    match ← step start with
    | .next => iterate step (start + 1) count
    | .leave v => return .leave v

/-- A proof on any exact interval only needs to relate the steps on
that interval. An inaccessible element cannot cause a failure. -/
theorem iterate_ext {α : Type} {f g : Nat → Option (Iteration α)} {start count : Nat}
    (agree : ∀ i, start ≤ i → i < start + count → f i = g i) :
    iterate f start count = iterate g start count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    rw [iterate, iterate, agree start (by omega) (by omega)]
    cases g start with
    | none => rfl
    | some action =>
      cases action with
      | leave => rfl
      | next => exact ih (fun i l h => agree i (by omega) (by omega))

/-- Shift the callback together with the start of its interval. -/
theorem iterate_shift {α : Type} (step : Nat → Option (Iteration α)) (offset start count : Nat) :
    iterate step (offset + start) count =
      iterate (fun i => step (offset + i)) start count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    rw [iterate, iterate]
    cases step (offset + start) with
    | none => rfl
    | some action =>
      cases action with
      | leave => rfl
      | next => exact ih (start + 1)

mutual
/-- Read-only function bodies with nested loops and local bindings.
There is no constructor for continuing outside a loop. -/
inductive Block (L : Language) (r : L.Kind) : L.Scope → Context → Type where
  /-- Final expression. -/
  | value {Γ} (x : Term L Γ r) : Block L r Γ .function
  /-- Explicit return from an iteration. -/
  | leave {Γ} (x : Term L Γ r) : Block L r Γ .iteration
  /-- Unit-valued arm at the end of an iteration. -/
  | unit {Γ} : Block L r Γ .iteration
  /-- A final conditional exits on success, then falls through to the
  next iteration on failure. -/
  | returnIf {Γ} (test : Term L Γ L.truth) (result : Term L Γ r) : Block L r Γ .iteration
  /-- A match whose branches can exit the surrounding function. -/
  | matchOn {Γ c k} (x : Term L Γ k) (branches : Dispatch L r Γ k c) : Block L r Γ c
  /-- Continue this loop. -/
  | next {Γ} : Block L r Γ .iteration
  /-- Conditional continuation and remaining statements. -/
  | skipWhen {Γ} (test : Term L Γ L.truth) (tail : Block L r Γ .iteration) :
      Block L r Γ .iteration
  /-- Conditional return from the enclosing function. -/
  | early {Γ c} (test : Term L Γ L.truth) (result : Term L Γ r) (tail : Block L r Γ c) :
      Block L r Γ c
  /-- Bind a name for the following statements only. -/
  | bind {Γ c k} (name : String) (note : Annotation) (x : Term L Γ k)
      (tail : Block L r ((name, k) :: Γ) c) : Block L r Γ c
  /-- Half-open range. Both bounds are evaluated before introducing the index. -/
  | range {Γ c} (name : String) (note : Annotation) (lo hi : Term L Γ L.size)
      (step : Block L r ((name, L.size) :: Γ) .iteration)
      (tail : Block L r Γ c) : Block L r Γ c

/-- Ordered alternatives retain the result type and enclosing loop context. -/
inductive Dispatch (L : Language) (r : L.Kind) : L.Scope → L.Kind → Context → Type where
  /-- Exhaustion is a failed evaluation. -/
  | nil {Γ k c} : Dispatch L r Γ k c
  /-- A successful arm gets its own lexically scoped bindings. -/
  | cons {Γ k c Δ} (pattern : L.Pattern k Δ) (body : Block L r (Δ ++ Γ) c)
      (rest : Dispatch L r Γ k c) : Dispatch L r Γ k c
end

variable {L : Language} {r : L.Kind}

mutual

/-- Print structured commands into the parser's tree, keeping early exits. -/
def Block.erase {Γ : L.Scope} {c : Context} : Block L r Γ c → Surface.Expr
  | .value x => x.erase
  | .leave x => .leave x.erase
  | .unit => .unitValue
  | .returnIf test result => .branch test.erase (.leave result.erase) .skip
  | .matchOn x branches => .casesOf x.erase branches.erase
  | .next => .next
  | .skipWhen test tail => .sequence (.branch test.erase .next .skip) tail.erase
  | .early test result tail => .early test.erase result.erase tail.erase
  | @Block.bind _ _ _ _ k name note x tail => .bind name (note.apply (L.spell k)) x.erase tail.erase
  | .range name note lo hi step tail =>
    .sequence (.rangeLoop name (note.apply (L.spell L.size)) lo.erase hi.erase step.erase) tail.erase

/-- Retain every arm, including explicit returns. -/
def Dispatch.erase {Γ : L.Scope} {k : L.Kind} {c : Context} :
    Dispatch L r Γ k c → Surface.Arms
  | .nil => .nil
  | .cons p body rest => .cons (L.pattern p) body.erase rest.erase
end

mutual

/-- The continuation follows a loop only if every iteration continued.
A failed operand or return never falls through to the continuation. -/
def Block.run (M : Meaning L) {Γ : L.Scope} {c : Context} :
    Block L r Γ c → M.Env Γ → Option (c.Output (M.Value r))
  | .value x, env => x.eval M env
  | .leave x, env => do return .leave (← x.eval M env)
  | .unit, _ => some .next
  | .returnIf test result, env => do
    if M.test (← test.eval M env) then return .leave (← result.eval M env)
    return .next
  | .matchOn x branches, env => do branches.run M (← x.eval M env) env
  | .next, _ => some .next
  | .skipWhen test tail, env => do
    if M.test (← test.eval M env) then return .next
    tail.run M env
  | .early test result tail, env => do
    if M.test (← test.eval M env) then return c.leave (← result.eval M env)
    tail.run M env
  | .bind _ _ x tail, env => do tail.run M (← x.eval M env, env)
  | .range _ _ lo hi step tail, env => do
    let start := M.bound (← lo.eval M env)
    let stop := M.bound (← hi.eval M env)
    let action ← iterate (fun i => step.run M (M.index i, env)) start (stop - start)
    match action with
    | .next => tail.run M env
    | .leave v => return c.leave v

/-- Selected branches run in the original control context. -/
def Dispatch.run (M : Meaning L) {Γ : L.Scope} {k : L.Kind} {c : Context} :
    Dispatch L r Γ k c → M.Value k → M.Env Γ → Option (c.Output (M.Value r))
  | .nil, _, _ => none
  | .cons p body rest, value, env =>
    match M.select p value with
    | some args => body.run M (prepend args env)
    | none => rest.run M value env
end

/-- Signature and body of a top-level function, with no unresolved locals. -/
structure Function (L : Language) (Γ : L.Scope) (r : L.Kind) where
  /-- Export status, including method bodies. -/
  visibility : Surface.Visibility
  /-- Declared function or method name. -/
  name : String
  /-- Term checked in the parameter environment. -/
  body : Block L r Γ .function

variable {Γ : L.Scope}

/-- Recover every declaration component read by the parser. -/
def Function.erase (fn : Function L Γ r) : Surface.Function :=
  ⟨fn.visibility, fn.name, Γ.map (fun p => (p.1, L.spell p.2)), L.spell r, fn.body.erase⟩

/-- A method uses a different parser entry point from a free function. -/
def Function.reader (fn : Function L Γ r) (text : String) : Option Surface.Function :=
  match fn.visibility with
  | .method => Surface.parseMethod text
  | .priv | .pub => Surface.parse text

/-- An exact check is required before using the typed interpreter. -/
def Function.checked (fn : Function L Γ r) (text : String) (M : Meaning L) (args : M.Env Γ) :
    Option (M.Value r) :=
  if fn.reader text = some fn.erase then fn.body.run M args else none

theorem Function.checked_iff {fn : Function L Γ r} {text : String} {M : Meaning L}
    {args : M.Env Γ} {v : M.Value r} :
    fn.checked text M args = some v ↔
      fn.reader text = some fn.erase ∧ fn.body.run M args = some v := by
  unfold checked
  split <;> simp_all

theorem Function.checked_eq {fn : Function L Γ r} {text : String} {M : Meaning L}
    {args : M.Env Γ} (ok : fn.reader text = some fn.erase) :
    fn.checked text M args = fn.body.run M args :=
  ite_eq_left ok

end Blood.Prove.Source.Typed
