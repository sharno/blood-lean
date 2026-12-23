import Blood.Compiler.Signature.Vector.Insert

namespace Blood.Compiler.Signature.Vector
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)

/-- The abstract vector model accounts for the u64 length limit.
Allocation and the concrete storage representation are separate. -/
def appendOne {α : Type} (xs : List α) (x : α) : Option (List α) :=
  if xs.length + 1 < 2^64 then some (xs ++ [x]) else none

/-- Execute one primitive. All writes use a resolved slot, even
when another operation has just consumed its own argument. -/
def mutate (eq : Equality) (lib : Calls) (sorter : Sorter) (imports : Imports) :
    {Γ : Scope} → {k : Option Kind} → Op Γ k → Env Γ → Option (Output Code.Value k × Env Γ)
  | _, _, .sort dst, env => do
    let sorted ← sorter (comparator lib) (dst.get env)
    return ((), dst.set sorted env)
  | _, _, .pop stack, env =>
    match stack.get env with
    | [] => some (false, env)
    | i :: rest => some (true, stack.set (i :: rest).dropLast env)
  | _, _, .pushIndex stack i, env => do
    let index ← i.eval (meaning eq lib) env
    let after ← appendOne (stack.get env) index
    return ((), stack.set after env)
  | _, _, .openSlot src i, env => do
    let (value, after) ← (Supply.take src i).run eq lib env
    return (some value, after)
  | _, _, .replace dst i value, env => do
    let index ← i.eval (meaning eq lib) env
    let (p, post) ← value.run eq lib env
    let (old, after) ← exchange (dst.get post) index p
    return (some old, dst.set after post)
  | _, _, .push dst value, env => do
    let (p, post) ← value.run eq lib env
    let after ← appendOne (dst.get post) p
    return ((), dst.set after post)
  | _, _, .truncate dst n, env => do
    let count ← n.eval (meaning eq lib) env
    if count ≤ (dst.get env).length then
      return ((), dst.set ((dst.get env).take count) env)
    else none
  | _, _, .insert dst pos value, env => do
    let i ← pos.eval (meaning eq lib) env
    let (item, post) ← (Supply.move value).run eq lib env
    let after ← insertVec (dst.get post) i item
    return ((), dst.set after post)
  | _, _, .insertAt dst pos p, env => do
    let i ← pos.eval (meaning eq lib) env
    let clone ← p.eval (meaning eq lib) env
    let after ← imports.insert (dst.get env) i clone
    return ((), dst.set after env)
  | _, _, .note dst p through, env => do
    let path ← p.eval (meaning eq lib) env
    let after ← imports.note (dst.get env) path through
    return ((), dst.set after env)

/-- Interpret vector effects and typed queries against the same library. -/
abbrev runtime (eq : Equality) (lib : Calls) (sorter : Sorter) (imports : Imports) :
    Runtime actions where
  toMeaning := meaning eq lib
  items := Empty.elim
  payload := Empty.elim
  act := mutate eq lib sorter imports

/-- The explicit insertion position and the consumed argument follow set. -/
abbrev insertion : Scope := [("set", .paths), ("pos", .size), ("p", .transfer)]

/-- The direct standard-library insertion is checked against the declared
precondition before its failure assertion can run. -/
def insertAt : Proc insertion where
  visibility := .priv
  name := "sg_path_insert_at"
  passing
    | "set" => .mutable
    | "p" => .moving
    | _ => .value
  body :=
    .requires (.two .le (read "pos") (.one .count (read "set"))) <|
    .act (.insert (slot "set") (read "pos") (slot "p"))

theorem exec_insert (eq : Equality) (lib : Calls) (sorter : Sorter) (imports : Imports)
    (ps : List ParamPath) (i : Nat) (x : ParamPath)
    (within : i ≤ ps.length) (fits : ps.length + 1 < 2^64) :
    insertAt.exec (runtime eq lib sorter imports) 0 (ps, i, some x, ()) =
      some (ps.take i ++ x :: ps.drop i, i, none, ()) := by
  simp [insertAt, Prove.Source.Typed.Control.Routine.exec, Stmt.run,
    Prove.Source.Typed.Term.eval, slot, Slot.get, Slot.set, Code.read, resolve, Ref.get, Ref.set,
    runtime, meaning, Code.binary, Code.unary, mutate, Supply.run, within, insertVec_at x within fits]

end Blood.Compiler.Signature.Vector
