import Blood.Prove.Source.Typed.Effects

namespace Blood.Prove.Source.Typed

variable {L : Language}

/-- A mutable procedure body, in an environment with statically known
types. An effect can affect only its designated local. -/
inductive Cmd (E : Effects L) : L.Scope → Type where
  /-- Bind a local until the end of this command. -/
  | bind {Γ k} (name : String) (note : Annotation) (value : Term L Γ k)
      (body : Cmd E ((name, k) :: Γ)) : Cmd E Γ
  /-- Update one existing local. -/
  | assign {Γ n k} (dest : Ref n k Γ) (value : Term L Γ k) : Cmd E Γ
  /-- Set an indexed field. -/
  | store {Γ n a b} (key : E.Target a b) (dest : Ref n a Γ)
      (index : Term L Γ L.size) (value : Term L Γ b) : Cmd E Γ
  /-- Append one element of the vector's type. -/
  | push {Γ n k} (dest : Ref n (E.vec k) Γ) (item : Term L Γ k) : Cmd E Γ
  /-- Attempt a pop. Break the enclosing loop on an empty vector. -/
  | pop {Γ n k} (dest : Ref n (E.vec k) Γ) : Cmd E Γ
  /-- Evaluate both statements unless the first exits. -/
  | seq {Γ} (first tail : Cmd E Γ) : Cmd E Γ
  /-- Test a Boolean, evaluating only the selected branch. -/
  | branch {Γ} (test : Term L Γ L.truth) (yes no : Cmd E Γ) : Cmd E Γ
  /-- Iterate over a vector expression. -/
  | forEach {Γ k} (name : String) (xs : Term L Γ (E.vec k))
      (step : Cmd E ((name, k) :: Γ)) : Cmd E Γ
  /-- Reevaluate the guard on every iteration. -/
  | whileLoop {Γ} (test : Term L Γ L.truth) (step : Cmd E Γ) : Cmd E Γ

variable {E : Effects L} {Γ : L.Scope}

/-- Surface statement tree, retaining each name and individual mutation. -/
def Cmd.erase {Γ : L.Scope} : Cmd E Γ → Surface.Expr
  | @bind _ _ _ k name note init body => .bind name (note.apply (L.spell k)) init.erase body.erase
  | @assign _ _ _ name _ _ x => .assign name x.erase
  | @store _ _ _ name _ _ key _ i v => .store (E.target key (.var name) i.erase) v.erase
  | @push _ _ _ name _ _ value =>
    .call (.field (.var name) "push") (.cons value.erase .nil)
  | @pop _ _ _ name _ _ => .discardOrBreak (.call (.field (.var name) "pop") .nil)
  | .seq first tail => .sequence first.erase tail.erase
  | .branch test yes no => .branch test.erase yes.erase no.erase
  | .forEach name xs step => .forEach name xs.erase step.erase
  | .whileLoop test step => .whileLoop test.erase step.erase

/-- Deterministic evaluation of a typed mutable command. Every loop has
an iteration budget. Failure of a read or write aborts the evaluation
instead of behaving as a break. -/
def Cmd.run (M : Mutable E) (budget : Nat) {Γ : L.Scope} :
    Cmd E Γ → M.Env Γ → Option (Flow × M.Env Γ)
  | .bind _ _ init body, s => do
    let value ← init.eval M.toMeaning s
    unbind (body.run M budget (value, s))
  | .assign dest value, s => do
    return (.normal, dest.set (← value.eval M.toMeaning s) s)
  | .store key dest index value, s => do
    let i ← index.eval M.toMeaning s
    let x ← value.eval M.toMeaning s
    let v ← M.update key (dest.get s) (M.bound i) x
    return (.normal, dest.set v s)
  | .push dest item, s => do
    let x ← item.eval M.toMeaning s
    let ys := M.items (dest.get s) ++ [x]
    return (.normal, dest.set (M.vector ys) s)
  | .pop dest, s =>
    let xs := M.items (dest.get s)
    if xs.isEmpty then some (.stop, s)
    else some (.normal, dest.set (M.vector xs.dropLast) s)
  | .seq first tail, s => follow (first.run M budget s) (tail.run M budget)
  | .branch test yes no, s => do
    if M.test (← test.eval M.toMeaning s) then yes.run M budget s else no.run M budget s
  | .forEach _ values step, s => do
    let xs ← values.eval M.toMeaning s
    each (step.run M budget) (M.items xs) s
  | .whileLoop test step, s =>
    loop (fun e => (test.eval M.toMeaning e).map M.test) (step.run M budget) budget s

/-- A procedure has no result expression. Its declaration includes
the parameter modes, which the client supplies in the type spelling. -/
structure Procedure (E : Effects L) (Γ : L.Scope) where
  /-- Public or module private. -/
  visibility : Surface.Visibility
  /-- Identifier. -/
  name : String
  /-- All statements. -/
  body : Cmd E Γ

/-- Erase an entire procedure, including its implicit unit result. -/
def Procedure.erase (proc : Procedure E Γ) : Surface.Function :=
  ⟨proc.visibility, proc.name, Γ.map (fun p => (p.1, L.spell p.2)), .unit, proc.body.erase⟩

/-- Only run the program when the whole declaration agreed. A break
escaping all loops cannot produce a result. -/
def Procedure.checked (proc : Procedure E Γ) (text : String) (M : Mutable E) (budget : Nat)
    (s : M.Env Γ) : Option (M.Env Γ) := do
  guard (Surface.parse text = some proc.erase)
  let (.normal, out) ← proc.body.run M budget s | none
  return out

end Blood.Prove.Source.Typed
