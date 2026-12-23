import Blood.Prove.Blocks.Erase

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

/-- Executed in source order. Writes are restricted to the scratch
parameter or the local vector of sort keys. -/
inductive Effect : Context → Type where
  /-- Discard all previous vector entries. -/
  | clear {Γ n} (sc : Ref n .scratch Γ) (field : Field) : Effect Γ
  /-- Append one block to the selected vector. -/
  | push {Γ n} (sc : Ref n .scratch Γ) (field : Field) (x : Term Γ .size) : Effect Γ
  /-- Reduce the vector length. -/
  | truncate {Γ n} (sc : Ref n .scratch Γ) (field : Field) (size : Term Γ .size) : Effect Γ
  /-- Write one cell of the stamp table. -/
  | stamp {Γ n} (sc : Ref n .scratch Γ) (idx : Term Γ .size) (v : Term Γ .word) : Effect Γ
  /-- Sort the local vector in place according to the Ord instance. -/
  | sort {Γ n} (out : Ref n .rows Γ) : Effect Γ
  /-- Evaluate two consecutive effects. -/
  | seq {Γ} (left right : Effect Γ) : Effect Γ
  /-- A scoped binding, removed before resuming the caller. -/
  | localValue {Γ t} (name : String) (init : Term Γ t)
      (tail : Effect ((name, t) :: Γ)) : Effect Γ
  /-- Conditional effect. -/
  | whenTrue {Γ} (test : Term Γ .bool) (action : Effect Γ) : Effect Γ
  /-- Both half-open range endpoints are evaluated in the incoming scope. -/
  | range {Γ} (n : String) (start limit : Term Γ .size)
      (step : Effect ((n, .size) :: Γ)) : Effect Γ
  /-- The body may change values used by the next test. -/
  | loop {Γ} (test : Term Γ .bool) (body : Effect Γ) : Effect Γ

/-- Behavior supplied by the standard sort and the compiler's stamp
allocator. Neither supplies an implementation of either graph routine. -/
structure Ops where
  /-- One fresh mark, using DENSE_DIFF_LIMIT as the capacity hint. -/
  reserve : Stamps → Nat → UInt32 × Stamps
  /-- The stable order on RankedBlock. -/
  sort : List Ranked → List Ranked

/-- The loop budget bounds successful iterations. At zero the condition
is still checked and an already finished loop succeeds. -/
def iterateWhile {α : Type} (test : α → Option Bool) (step : α → Option α) :
    Nat → α → Option α
  | 0, state => do if ← test state then none else some state
  | fuel+1, state => do
    if ← test state then iterateWhile test step fuel (← step state) else some state

/-- Evaluate the body once for each index, then remove the loop index. -/
def runRange {Γ : Context} {n : String} (start limit : Nat)
    (step : Env ((n, .size) :: Γ) → Option (Env ((n, .size) :: Γ))) (env : Env Γ) :
    Option (Env Γ) :=
  (List.range' start (limit - start)).foldlM (fun s i => (step (i, s)).map Prod.snd) env

/-- Disallow out-of-bounds stamp writes rather than relying on the
behavior of List.set when a position does not exist. -/
def Stamps.set (s : Stamps) (i : Nat) (v : UInt32) : Option Stamps :=
  if i < s.cells.length then some { s with cells := s.cells.set i v } else none

/-- Execution on a typed environment. All bounds checks and changes to
the scratch object occur at their original positions in the program. -/
def Effect.run {Γ : Context} (ops : Ops) (budget : Nat) :
    Effect Γ → Env Γ → Option (Env Γ)
  | .clear sc field, env => some (sc.set (field.write (sc.get env) []) env)
  | .push sc field x, env => do
    let input := sc.get env
    let xs := field.read input
    guard (xs.length + 1 < 2^64)
    return sc.set (field.write input (xs ++ [← x.eval env])) env
  | .truncate sc field size, env => do
    let input := sc.get env
    let xs := field.read input
    let count ← size.eval env
    guard (count ≤ xs.length)
    return sc.set (field.write input (xs.take count)) env
  | .stamp sc idx v, env => do
    let input := sc.get env
    let stamps ← input.stamps.set (← idx.eval env) (← v.eval env)
    return sc.set { input with stamps } env
  | .sort out, env => some (out.set (ops.sort (out.get env)) env)
  | .seq a b, env => (a.run ops budget env).bind (b.run ops budget)
  | .localValue _ x body, env => do
    let done ← body.run ops budget (← x.eval env, env)
    return done.2
  | .whenTrue test body, env => do
    if ← test.eval env then body.run ops budget env else some env
  | .range n l h body, env => do
    runRange (n := n) (← l.eval env) (← h.eval env) (body.run ops budget) env
  | .loop test body, env =>
    iterateWhile (fun e => test.eval e) (body.run ops budget) budget env

/-- Reconstruct the source sequences, retaining every effect. -/
def Effect.erase {Γ : Context} : Effect Γ → Surface.Expr
  | .clear sc f => method (.field (variableExpr sc) f.name) "clear"
  | .push sc f x => method (.field (variableExpr sc) f.name) "push" [x.erase]
  | .truncate sc f x => method (.field (variableExpr sc) f.name) "truncate" [x.erase]
  | .stamp sc i v => method (.field (variableExpr sc) "dom_stamp") "set" [i.erase, v.erase]
  | .sort out => method (variableExpr out) "sort"
  | .seq a b => .sequence a.erase b.erase
  | .localValue name x body => .bind name none x.erase body.erase
  | .whenTrue test body => .branch test.erase body.erase .skip
  | .range n lo hi body => .rangeLoop n none lo.erase hi.erase body.erase
  | .loop test body => .whileLoop test.erase body.erase

end Blood.Prove.Blocks
