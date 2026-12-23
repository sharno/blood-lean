import Blood.Compiler.Own.Raw.Source.RunChild

namespace Blood.Compiler.Own.Raw.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Overlap (Key)
open Intern (Base base)
open Surface (Expr)

/-- A mutating call can fail before returning the updated tree. -/
structure Imports where
  /-- own_path_root -/
  root : State → Root → Option Answer
  /-- own_path_child -/
  child : State → Id → Key → Option Answer

/-- Typed right sides that return a path id and may update the tree. -/
inductive Rhs (Γ : language.Scope) where
  /-- A read-only expression. -/
  | value (x : Term Γ .pathId)
  /-- Root lookup, passing the exclusive tree argument. -/
  | root (dst : TreeRef Γ) (r : Term Γ .root)
  /-- One projected path lookup. -/
  | child (dst : TreeRef Γ) (up : Term Γ .pathId) (step : Term Γ .step)

/-- The only vector loop required by the two wrappers iterates a
slice. Its assignment target and call arguments remain independent. -/
inductive Loop : language.Scope → Type where
  /-- Evaluate the RHS before assigning. -/
  | assign {Γ name} (dest : Ref name Kind.pathId Γ) (rhs : Rhs Γ) : Loop Γ
  /-- Introduce the current step under a lexical binding. -/
  | forEach {Γ} (name : String) (xs : Term Γ .slice)
      (action : Loop ((name, .step) :: Γ)) : Loop Γ

/-- Local binding, mutation and final value. -/
inductive Forward : language.Scope → Type where
  /-- Return the id named by the expression. -/
  | result {Γ} (x : Term Γ .pathId) : Forward Γ
  /-- Bind the value of a possibly mutating call. -/
  | bind {Γ} (name : String) (rhs : Rhs Γ)
      (tail : Forward ((name, .pathId) :: Γ)) : Forward Γ
  /-- Run a statement and continue. -/
  | act {Γ} (change : Loop Γ) (tail : Forward Γ) : Forward Γ

variable {Γ : language.Scope}

/-- Preserve exclusive argument markers. -/
def Rhs.erase : Rhs Γ → Expr
  | .value x => x.erase
  | .root _ r => .call (.var "own_path_root")
    (.cons (.byMut (.var "tree")) (.cons r.erase .nil))
  | .child _ up x => .call (.var "own_path_child")
    (.cons (.byMut (.var "tree")) (.cons up.erase (.cons x.erase .nil)))

/-- Both the loop's binder and the assignment target are retained. -/
def Loop.erase {Γ : language.Scope} : Loop Γ → Expr
  | @assign _ name _ rhs => .assign name rhs.erase
  | .forEach name xs action => .forEach name xs.erase action.erase

/-- The syntax distinguishes initialization from assignment. -/
def Forward.erase {Γ : language.Scope} : Forward Γ → Expr
  | .result x => x.erase
  | .bind name rhs tail => .bind name none rhs.erase tail.erase
  | .act action tail => .sequence action.erase tail.erase

/-- No captured state. Every call uses the tree in the environment at
that iteration. -/
def Rhs.eval (lib : Imports) : Rhs Γ → Env Γ → Option (Env Γ × Id)
  | .value x, s => do return (s, ← x.eval (meaning unavailable) s)
  | .root dst r, s => do
    let out ← lib.root (dst.get s) (← r.eval (meaning unavailable) s)
    return (dst.set out.state s, out.id)
  | .child dst up x, s => do
    let i ← up.eval (meaning unavailable) s
    let step ← x.eval (meaning unavailable) s
    let out ← lib.child (dst.get s) i step
    return (dst.set out.state s, out.id)

/-- Capture the iterable once. Discard only the iteration-local step. -/
def Loop.run (lib : Imports) {Γ : language.Scope} : Loop Γ → Env Γ → Option (Env Γ)
  | .assign dst rhs, s => do
    let (after, id) ← rhs.eval lib s
    return dst.set id after
  | .forEach _ xs action, s => do
    let values ← xs.eval (meaning unavailable) s
    values.foldlM (fun env x => (action.run lib (x, env)).map Prod.snd) s

/-- Normal completion propagates both the returned ordinal and writes. -/
def Forward.run (lib : Imports) {Γ : language.Scope} : Forward Γ → Env Γ → Option (Env Γ × Id)
  | .result x, s => do return (s, ← x.eval (meaning unavailable) s)
  | .bind _ rhs tail, s => do
    let (after, i) ← rhs.eval lib s
    let (final, returned) ← tail.run lib (i, after)
    return (final.2, returned)
  | .act change tail, s => (change.run lib s).bind (tail.run lib)

/-- Mutable tree followed by explicit read-only arguments. -/
structure Wrapper (Γ : language.Scope) where
  /-- Procedure name. -/
  name : String
  /-- Complete body. -/
  body : Forward (("tree", .mutTree) :: Γ)

/-- The full header carries every parameter mode. -/
def Wrapper.erase (f : Wrapper Γ) : Surface.Function :=
  ⟨.priv, f.name, ("tree", spell .mutTree) :: Γ.map (fun p => (p.1, spell p.2)),
    spell .pathId, f.body.erase⟩

/-- Collect the final tree and returned path. -/
def Wrapper.run (f : Wrapper Γ) (lib : Imports) (s : State) (args : Env Γ) : Option Answer :=
  (f.body.run lib (s, args)).map fun (xs, i) => ⟨xs.1, i⟩

/-- A changed body has no interpretation under the previous certificate. -/
def Wrapper.checked (f : Wrapper Γ) (text : String) (lib : Imports) (s : State) (args : Env Γ) :
    Option Answer := if Surface.parse text = some f.erase then f.run lib s args else none

end Blood.Compiler.Own.Raw.Source
