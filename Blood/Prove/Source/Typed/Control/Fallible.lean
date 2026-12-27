import Blood.Prove.Source.Typed.Control.Eval
import Blood.Prove.Source.Typed.Control.Guard

/-! Fallible procedures and value-producing blocks inside them. A Blood
failure carries a diagnostic *and* the caller-visible state. The outer
Option is reserved for malformed or unsupported execution. -/
namespace Blood.Prove.Source.Typed.Control

variable {L : Language} {A : Actions L}

/-- Control from a block in a unit-returning fallible procedure. -/
inductive Transfer (ε α : Type) where
  /-- Leave the block normally with a local value. -/
  | value (x : α)
  /-- Exit the surrounding procedure, skipping any continuation. -/
  | leave
  /-- Propagate an error past remaining local statements. -/
  | failed (error : ε)
deriving DecidableEq

/-- Type of a procedure block result, including mutations on failure. -/
abbrev Execution (M : Runtime A) (err : L.Kind) (Γ : L.Scope) (k : Option L.Kind) :=
  Option (Transfer (M.Value err) (Output M.Value k) × M.Env Γ)

mutual
/-- A procedure may contain an expression-valued block, so failure
cannot be represented as the absence of the expression's value. -/
inductive Fallible (A : Actions L) (err : L.Kind) : L.Scope → Option L.Kind → Type where
  /-- Read an ordinary expression. -/
  | value {Γ k} (x : Term L Γ k) : Fallible A err Γ (some k)
  /-- An explicit unit expression is distinct from an empty block in the source. -/
  | unitValue {Γ} : Fallible A err Γ none
  /-- Return a Boolean without calling the mutating right operand when the left is false. -/
  | andEffect {Γ} (test : Term L Γ L.truth) (op : A.Op Γ (some L.truth)) :
      Fallible A err Γ (some L.truth)
  /-- Evaluate just one arm, keeping its effects and any diagnostic. -/
  | branch {Γ k} (test : Term L Γ L.truth) (yes no : Fallible A err Γ k) : Fallible A err Γ k
  /-- Pattern bindings are visible in the success arm alone. -/
  | guarded {Γ Δ k} (test : Guard L Γ Δ) (yes : Fallible A err (Δ ++ Γ) k)
      (no : Fallible A err Γ k) : Fallible A err Γ k
  /-- Negating a pattern guard discards its bindings even if it matched. -/
  | unlessGuard {Γ Δ} (test : Guard L Γ Δ) (no : Fallible A err Γ none) : Fallible A err Γ none
  /-- Return an error from a block of any result type. -/
  | raise {Γ k} (e : Term L Γ err) : Fallible A err Γ k
  /-- Conditional early exit from a procedure. -/
  | leaveIf {Γ} (test : Term L Γ L.truth) (tail : Fallible A err Γ none) : Fallible A err Γ none
  /-- A conditional effect. -/
  | whenTrue {Γ} (test : Term L Γ L.truth) (body : Fallible A err Γ none) : Fallible A err Γ none
  /-- Mutations in the condition survive either outcome. -/
  | whenEffect {Γ} (test : A.Op Γ (some L.truth)) (body : Fallible A err Γ none) :
      Fallible A err Γ none
  /-- Bind a pattern only inside the successful arm. -/
  | whenLet {Γ a Δ} (x : Term L Γ a) (pat : L.Pattern a Δ)
      (body : Fallible A err (Δ ++ Γ) none) : Fallible A err Γ none
  /-- A fallible unit call followed by a question mark. An optional
  error payload terminates the enclosing procedure with the updated state. -/
  | propagate {Γ a} (reason : A.Optional a err) (call : A.Op Γ (some a)) : Fallible A err Γ none
  /-- A value-returning fallible import. The two projections describe
  the mutually exclusive error and result cases of its return type. -/
  | tryValue {Γ a b} (reason : A.Optional a err) (result : A.Optional a b)
      (call : A.Op Γ (some a)) : Fallible A err Γ (some b)
  /-- Keep the type and scope of each effect. -/
  | act {Γ k} (op : A.Op Γ k) : Fallible A err Γ k
  /-- A scope-local cleanup on failure. It runs in the state left by the
  failed operation and propagates its original diagnostic unchanged. -/
  | errdefer {Γ k} (op : A.Op Γ none) (tail : Fallible A err Γ k) : Fallible A err Γ k
  /-- A block in the common control language without typed failures. -/
  | plain {Γ} (body : Stmt A none Γ) : Fallible A err Γ none
  /-- A let binding whose initializer may fail or mutate the caller. -/
  | bind {Γ a k} (name : String) (note : Annotation) (init : Fallible A err Γ (some a))
      (tail : Fallible A err ((name, a) :: Γ) k) : Fallible A err Γ k
  /-- Unwrap or execute the explicit else block in the old scope. -/
  | unpack {Γ a b k} (name : String) (wrap : A.Optional a b) (x : Term L Γ a)
      (fallback : Fallible A err Γ k) (tail : Fallible A err ((name, b) :: Γ) k) :
      Fallible A err Γ k
  /-- A two-arm match. The second arm must match explicitly. -/
  | matchTwo {Γ a k Δ} (x : Term L Γ a) (pat : L.Pattern a Δ)
      (body : Fallible A err (Δ ++ Γ) k) (other : L.Pattern a []) (alt : Fallible A err Γ k) :
      Fallible A err Γ k
  /-- Ordered pattern matching, with the same failure effect in every arm. -/
  | casesOf {Γ a k} (x : Term L Γ a) (arms : Branches A err a Γ k) : Fallible A err Γ k
  /-- Capture both endpoints once and introduce the index afresh at every iteration. -/
  | range {Γ} (name : String) (note : Annotation) (lo hi : Term L Γ L.size)
      (body : Fallible A err ((name, L.size) :: Γ) none) : Fallible A err Γ none
  /-- Apply the continuation only following normal exit. -/
  | seq {Γ k} (first : Fallible A err Γ none) (tail : Fallible A err Γ k) : Fallible A err Γ k
  /-- Only a typed failure enters the handlers, using the state at the failure site. -/
  | handle {Γ k} (body : Fallible A err Γ k) (arms : Branches A err err Γ k) : Fallible A err Γ k

/-- Match and catch arms share their scope discipline. The subject of a
match can have a different type from the errors raised in its arms. -/
inductive Branches (A : Actions L) (err : L.Kind) : L.Kind → L.Scope → Option L.Kind → Type where
  /-- Reaching the end is outside the supported exhaustive fragment. -/
  | nil {a Γ k} : Branches A err a Γ k
  /-- Re-raise the caught value without changing the current environment. -/
  | forward {Γ k} : Branches A err err Γ k
  /-- Try this pattern before the remaining patterns. -/
  | cons {a Γ k Δ} (pat : L.Pattern a Δ) (body : Fallible A err (Δ ++ Γ) k)
      (tail : Branches A err a Γ k) : Branches A err a Γ k
end

/-- A handler pattern matches an error produced by the protected block. -/
abbrev Handlers (A : Actions L) (err : L.Kind) := Branches A err err

namespace Fallible
variable {err : L.Kind} {Γ : L.Scope}

mutual
/-- Preserve the checked syntax and the exact failure site. -/
def erase {Γ : L.Scope} {k : Option L.Kind} : Fallible A err Γ k → Surface.Expr
  | .value x => x.erase
  | .unitValue => .unitValue
  | .andEffect test op => .binary .and test.erase (A.erase op)
  | .branch test yes no => .branch test.erase yes.erase no.erase
  | .guarded test yes no => .branch test.erase yes.erase no.erase
  | .unlessGuard test no => .branch (.unary .not test.erase) no.erase .skip
  | .raise e => .raise e.erase
  | .leaveIf test tail => .early test.erase .skip tail.erase
  | .whenTrue test body => .branch test.erase body.erase .skip
  | .whenEffect test body => .branch (A.erase test) body.erase .skip
  | .whenLet x pat body => .branch (.isTag x.erase (L.pattern pat)) body.erase .skip
  | .propagate _ call => .propagate (A.erase call)
  | .tryValue _ _ call => .propagate (A.erase call)
  | .act op => A.erase op
  | .errdefer op tail => .errdefer (A.erase op) tail.erase
  | .plain body => body.erase
  | @Fallible.bind _ _ _ _ a _ name note x tail =>
    .bind name (note.apply (L.spell a)) x.erase tail.erase
  | .unpack name _ x alt tail => .unpackBlock name x.erase alt.erase tail.erase
  | .matchTwo x pat body other alt => .casesOf x.erase
      (.cons (L.pattern pat) body.erase (.cons (L.pattern other) alt.erase .nil))
  | .casesOf x arms => .casesOf x.erase (eraseArms arms)
  | .range name note lo hi body =>
    .rangeLoop name (note.apply (L.spell L.size)) lo.erase hi.erase body.erase
  | .seq first tail => .sequence first.erase tail.erase
  | .handle body arms => .handle body.erase (eraseArms arms)

/-- Keep field names, arm order and the entire body of each alternative. -/
def eraseArms {a : L.Kind} {Γ : L.Scope} {k : Option L.Kind} :
    Branches A err a Γ k → Surface.Arms
  | .nil => .nil
  | .forward => .forward
  | .cons pat body tail => .cons (L.pattern pat) body.erase (eraseArms tail)
end

/-- Propagate failure and early return, regardless of the continuation's
result type. The continuation receives the new environment on success. -/
def proceed {M : Runtime A} {i k : Option L.Kind} (x : Execution M err Γ i)
    (tail : Output M.Value i → M.Env Γ → Execution M err Γ k) : Execution M err Γ k := do
  match ← x with
  | (.value item, post) => tail item post
  | (.failed e, post) => return (.failed e, post)
  | (.leave, post) => return (.leave, post)

/-- Drop only the locals introduced by a pattern, on every exit path. -/
def pop {M : Runtime A} {k : Option L.Kind} (Δ : L.Scope) (x : Execution M err (Δ ++ Γ) k) :
    Execution M err Γ k :=
  x.map fun (result, post) => (result, dropBindings Δ post)

/-- A question mark in a loop exits on the first failure, with precisely
the state produced by that iteration. Body evaluation is never retried. -/
def iterate {M : Runtime A} (step : Nat → M.Env Γ → Execution M err Γ none) :
    Nat → Nat → M.Env Γ → Execution M err Γ none
  | _, 0, env => some (.value (), env)
  | i, n+1, env => proceed (step i env) fun _ post => iterate step (i+1) n post

mutual
/-- Evaluate the block in lexical order, checking every physical read. -/
def run (M : Runtime A) (fuel : Nat) :
    {Γ : L.Scope} → {k : Option L.Kind} → Fallible A err Γ k → M.Env Γ → Execution M err Γ k
  | _, _, .value x, env => do return (.value (← x.eval M.toMeaning env), env)
  | _, _, .unitValue, env => some (.value (), env)
  | _, _, .andEffect test op, env => do
    if M.test (← test.eval M.toMeaning env) then
      let (answer, post) ← M.act op env
      return (.value answer, post)
    else return (.value (M.boolean false), env)
  | _, _, .branch test yes no, env => do
    if M.test (← test.eval M.toMeaning env) then yes.run M fuel env else no.run M fuel env
  | _, _, .guarded test yes no, env => do
    match ← test.eval M.toMeaning env with
    | some locals => pop _ (yes.run M fuel (prepend locals env))
    | none => no.run M fuel env
  | _, _, .unlessGuard test no, env => do
    match ← test.eval M.toMeaning env with
    | some _ => return (.value (), env)
    | none => no.run M fuel env
  | _, _, .raise e, env => do return (.failed (← e.eval M.toMeaning env), env)
  | _, _, .leaveIf test tail, env => do
    if M.test (← test.eval M.toMeaning env) then return (.leave, env) else tail.run M fuel env
  | _, _, .whenTrue test body, env => do
    if M.test (← test.eval M.toMeaning env) then body.run M fuel env else return (.value (), env)
  | _, _, .whenEffect test body, env => do
    let (answer, post) ← M.act test env
    if M.test answer then body.run M fuel post else return (.value (), post)
  | _, _, .whenLet x pat body, env => do
    match M.select pat (← x.eval M.toMeaning env) with
    | some locals => pop _ (body.run M fuel (prepend locals env))
    | none => return (.value (), env)
  | _, _, .propagate reason call, env => do
    let (result, post) ← M.act call env
    match M.payload reason result with
    | some e => return (.failed e, post)
    | none => return (.value (), post)
  | _, _, .tryValue reason result call, env => do
    let (out, post) ← M.act call env
    match M.payload reason out, M.payload result out with
    | some e, none => return (.failed e, post)
    | none, some x => return (.value x, post)
    | some _, some _ | none, none => none
  | _, _, .errdefer op tail, env => do
    match ← tail.run M fuel env with
    | (.failed e, post) =>
      let (_, clean) ← M.act op post
      return (.failed e, clean)
    | (.value x, post) => return (.value x, post)
    | (.leave, post) => return (.leave, post)
  | _, _, .act op, env => do
    let (result, post) ← M.act op env
    return (.value result, post)
  | _, _, .plain body, env => do
    match ← body.run M fuel env with
    | (.normal, post) => return (.value (), post)
    | (.returned (), post) => return (.leave, post)
    | (.skip, _) | (.stop, _) | (.yielded _, _) | (.recur _, _) => none
  | _, _, .bind name _ init tail, env =>
    proceed (init.run M fuel env) fun x post =>
      pop [(name, _)] (tail.run M fuel (x, post))
  | _, _, .unpack name wrap x alt tail, env => do
    match M.payload wrap (← x.eval M.toMeaning env) with
    | none => alt.run M fuel env
    | some item => pop [(name, _)] (tail.run M fuel (item, env))
  | _, _, .matchTwo x pat body other alt, env => do
    let subject ← x.eval M.toMeaning env
    match M.select pat subject with
    | some locals => pop _ (body.run M fuel (prepend locals env))
    | none =>
      let _ ← M.select other subject
      alt.run M fuel env
  | _, _, .casesOf x arms, env => do
    runArms M fuel arms (← x.eval M.toMeaning env) env
  | _, _, .range name _ lo hi body, env => do
    let start := M.bound (← lo.eval M.toMeaning env)
    let limit := M.bound (← hi.eval M.toMeaning env)
    iterate (M := M) (err := err)
      (fun i post => pop [(name, _)] (body.run M fuel (M.index i, post)))
      start (limit - start) env
  | _, _, .seq first tail, env =>
    proceed (first.run M fuel env) fun _ post => tail.run M fuel post
  | _, _, .handle body arms, env => do
    match ← body.run M fuel env with
    | (.failed e, post) => runArms M fuel arms e post
    | (.value x, post) => return (.value x, post)
    | (.leave, post) => return (.leave, post)

/-- The first match exits the dispatch even if its body fails. Later
arms only see the original subject, and only when earlier patterns missed. -/
def runArms (M : Runtime A) (fuel : Nat) :
    {a : L.Kind} → {Γ : L.Scope} → {k : Option L.Kind} → Branches A err a Γ k → M.Value a → M.Env Γ →
      Execution M err Γ k
  | _, _, _, .nil, _, _ => none
  | _, _, _, .forward, e, env => some (.failed e, env)
  | _, _, _, .cons pat body tail, e, env =>
    match M.select pat e with
    | some locals => pop _ (body.run M fuel (prepend locals env))
    | none => runArms M fuel tail e env
end

/-- A forwarding catch leaves every result, including its post-state,
identical to that of its protected operation. -/
theorem handle_forward {k : Option L.Kind} (q : Fallible A err Γ k)
    (M : Runtime A) (fuel : Nat) (env : M.Env Γ) :
    (Fallible.handle q .forward).run M fuel env = q.run M fuel env := by
  rw [run]
  cases q.run M fuel env with
  | none => rfl
  | some pair => obtain ⟨result, _⟩ := pair; cases result <;> rfl

/-- Expose a typed error or successful return and the final environment. -/
def exec (q : Fallible A err Γ none) (M : Runtime A) (fuel : Nat) (env : M.Env Γ) :
    Option (Except (M.Value err) Unit × M.Env Γ) := do
  match ← q.run M fuel env with
  | (.leave, post) | (.value (), post) => return (.ok (), post)
  | (.failed e, post) => return (.error e, post)

/-- A function returning a value cannot finish with a bare return.
Both the result and an error carry the state at the point of exit. -/
def execValue {k : L.Kind} (q : Fallible A err Γ (some k)) (M : Runtime A) (fuel : Nat)
    (env : M.Env Γ) : Option (Except (M.Value err) (M.Value k) × M.Env Γ) := do
  match ← q.run M fuel env with
  | (.value x, post) => return (.ok x, post)
  | (.failed e, post) => return (.error e, post)
  | (.leave, _) => none

/-- Source signature includes the parameter modes and error declaration. -/
def declare {k : Option L.Kind} (q : Fallible A err Γ k) (visibility : Surface.Visibility)
    (name : String) (passing : String → Passing) : Surface.Function :=
  ⟨visibility, name, Γ.map (fun p => (p.1, (passing p.1).apply (L.spell p.2))),
   (k.map L.spell).getD .unit, .fails (L.spell err) [] q.erase⟩

/-- Refuse any change to the parsed procedure before execution. -/
def checked (q : Fallible A err Γ none) (visibility : Surface.Visibility)
    (name : String) (passing : String → Passing) (text : String) (M : Runtime A) (fuel : Nat)
    (env : M.Env Γ) :=
  if Surface.parse text = some (q.declare visibility name passing) then q.exec M fuel env else none

/-- Check the return type and failure declaration before accepting the
implementation of a value-producing function. -/
def checkedValue {k : L.Kind} (q : Fallible A err Γ (some k)) (visibility : Surface.Visibility)
    (name : String) (passing : String → Passing) (text : String) (M : Runtime A) (fuel : Nat)
    (env : M.Env Γ) :=
  if Surface.parse text = some (q.declare visibility name passing) then
    q.execValue M fuel env
  else none

end Fallible
end Blood.Prove.Source.Typed.Control
