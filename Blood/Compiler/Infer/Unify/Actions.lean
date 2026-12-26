import Blood.Compiler.Infer.Unify.Language

namespace Blood.Compiler.Infer.Unify.Source
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Actions Runtime Output)
open Occurs (State)

/-- The checkpoint operations can be linked independently of the recursive solver. -/
structure Library where
  /-- Push an undo position. -/
  mark : Table → Option (Mark × Table)
  /-- Rewind and close the indicated mark. -/
  rollback : Table → Mark → Option Table
  /-- Close the innermost mark. -/
  close : Table → Option Table
  /-- The recursive comparison gets both mutable arguments. -/
  go : Go

/-- A failing comparison has exactly one kind of payload. -/
inductive Failure : Kind → Kind → Type where
  /-- Discard unit and extract any error. -/
  | reason : Failure .outcome .error

/-- Each mutable parameter is resolved in the lexical scope of its call. -/
inductive Effect : Scope → Option Kind → Type where
  /-- Start a transaction. -/
  | mark {Γ} (d : Ref "inf" Kind.state Γ) : Effect Γ (some .mark)
  /-- Close a successful transaction. -/
  | close {Γ} (d : Ref "inf" Kind.state Γ) : Effect Γ none
  /-- Restore an earlier snapshot. -/
  | rollback {Γ} (d : Ref "inf" Kind.state Γ) (m : Term Γ .mark) : Effect Γ none
  /-- Compare a pair, in the requested direction. -/
  | go {Γ} (d : Ref "inf" Kind.state Γ) (ns : Term Γ .types) (sigs : Term Γ .sigs)
      (cache : Ref "seen" Kind.memo Γ) (a b : Term Γ .ty) (rel : Term Γ .rel) :
      Effect Γ (some .outcome)

/-- All four calls take the inference table by mutable reference. -/
def invoke (fn : Surface.Expr) (args : Surface.Args) : Surface.Expr :=
  .call fn (.cons (.byMut (.var "inf")) args)

/-- Call syntax distinguishes mutable arguments from values. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := Failure
  Op := Effect
  erase := fun
    | .mark _ => invoke (.field (.var "InferTable") "mark") .nil
    | .close _ => invoke (.var "infer_close_mark") .nil
    | .rollback _ m => invoke (.field (.var "InferTable") "rollback") (.cons m.erase .nil)
    | .go _ ns sigs _ a b rel => invoke (.var "infer_unify_go") <|
        .cons ns.erase <| .cons sigs.erase <| .cons (.byMut (.var "seen")) <|
        .cons a.erase <| .cons b.erase <| .cons rel.erase .nil

/-- The two returned mutable values are installed before inspecting
the comparison result. Even a failed child can have changed both. -/
def act (lib : Library) : {Γ : Scope} → {k : Option Kind} → Effect Γ k → Environment Value Γ →
    Option (Output Value k × Environment Value Γ)
  | _, _, .mark d, env => do
    let s := d.get env
    let (m, t) ← lib.mark s.arena.table
    return (m, d.set (replace s t) env)
  | _, _, .close d, env => do
    let s := d.get env
    let t ← lib.close s.arena.table
    return ((), d.set (replace s t) env)
  | _, _, .rollback d m, env => do
    let s := d.get env
    let t ← lib.rollback s.arena.table (← m.eval meaning env)
    return ((), d.set (replace s t) env)
  | _, _, .go d ns sigs cache a b rel, env => do
    let out ← lib.go (d.get env) (cache.get env)
      ⟨← ns.eval meaning env, ← sigs.eval meaning env, ← a.eval meaning env,
        ← b.eval meaning env, ← rel.eval meaning env⟩
    return (out.answer, d.set out.state (cache.set out.memo env))

/-- Unsupported execution remains distinct from a typed diagnostic. -/
abbrev runtime (lib : Library) : Runtime actions where
  toMeaning := meaning
  items := Empty.elim
  payload := fun
    | .reason, .ok () => none
    | .reason, .error e => some e
  act := act lib

end Blood.Compiler.Infer.Unify.Source
