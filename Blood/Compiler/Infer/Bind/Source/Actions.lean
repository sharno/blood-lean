import Blood.Compiler.Infer.Bind.Source.Language

namespace Blood.Compiler.Infer.Solver
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning prepend)
open Prove.Source.Typed.Control (Actions Runtime Output Stmt Fallible Transfer dropBindings)
open Occurs (State)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-- Five independent declarations, each with the state it actually observes. -/
structure Library where
  /-- Root lookup. -/
  find : Table → Var → Option (Var × Table)
  /-- Resolve the type argument before dispatch. -/
  resolve : Arena → List Ty → TypeId → Option (TypeId × Arena)
  /-- Merge a pair of free classes. -/
  union : Arena → Var → Var → Option Attempt
  /-- Check for a cycle, updating both scratch and parent links. -/
  occurs : State → List Ty → Var → TypeId → Option (Bool × State)
  /-- Record and update the binding. -/
  setSlot : Table → Nat → Slot → Option Table

/-- The result of a fallible call can carry a diagnostic. -/
inductive Failure : Kind → Kind → Type where
  /-- Unification errors are the sole failure family in these procedures. -/
  | reason : Failure .outcome .error

/-- Effects are statically distinguished by result type and argument list. -/
inductive Effect : Scope → Option Kind → Type where
  /-- Possible path compression. -/
  | find {Γ} (d : Dest Γ) (v : Term Γ .var) : Effect Γ (some .var)
  /-- Resolve with the updated table. -/
  | resolve {Γ} (d : Dest Γ) (ns : Term Γ .types) (t : Term Γ .ty) : Effect Γ (some .ty)
  /-- Union can fail and update the environment. -/
  | union {Γ} (d : Dest Γ) (v w : Term Γ .var) : Effect Γ (some .outcome)
  /-- The occurs check may still write when returning false. -/
  | occurs {Γ} (d : Dest Γ) (ns : Term Γ .types) (v : Term Γ .var) (t : Term Γ .ty) :
      Effect Γ (some .bool)
  /-- Install the proposed slot. -/
  | setSlot {Γ} (d : Dest Γ) (i : Term Γ .size) (slot : Term Γ .slot) : Effect Γ none

/-- Reconstruct the mutable receiver and original argument order. -/
def invoke (name : String) (args : Surface.Args) : Surface.Expr :=
  .call (.field (.var "InferTable") name) (.cons (.byMut (.var "inf")) args)

/-- Every operation erases to an ordinary Blood call. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := Failure
  Op := Effect
  erase := fun
    | .find _ v => invoke "find" (.cons v.erase .nil)
    | .resolve _ xs t => invoke "resolve" (.cons xs.erase (.cons t.erase .nil))
    | .union _ x y => invoke "union_vars" (.cons x.erase (.cons y.erase .nil))
    | .occurs _ xs x t => invoke "occurs" (.cons xs.erase (.cons x.erase (.cons t.erase .nil)))
    | .setSlot _ i s => .call (.var "infer_set_slot")
        (.cons (.byMut (.var "inf")) (.cons i.erase (.cons s.erase .nil)))

/-- Read projected columns and coordinates. -/
def unary {a b : Kind} : Unary a b → Value a → Option (Value b)
  | .varIndex, v => some v.index
  | .tyIndex, t => some t.index
  | .ofIndex, i => some ⟨i⟩
  | .nodes, xs => some xs
  | .tys, s => some s.arena.tys
  | .slots, s => some s.arena.table.rows.slots
  | .ranks, s => some s.arena.table.rows.ranks
  | .len, xs => some xs.length

/-- A missing indexed read is a failed interpretation. -/
def binary {a b c : Kind} : Binary a b c → Value a → Value b → Option (Value c)
  | .lt, x, y => some (decide (x < y))
  | .ge, x, y => some (decide (x ≥ y))
  | .get, xs, i => xs[i]?

/-- Construct slots and diagnostic records. -/
def make {Γ : Scope} {k : Kind} : Make Γ k → Environment Value Γ → Option (Value k)
  | .bound, (t, ()) => some (.bound t)
  | .mismatch, (x, y, ()) => some (.mismatch x y)
  | .cycle, (v, t, ()) => some (.cycle v t)

/-- The variable pattern never matches a concrete row. -/
def select {k : Kind} {Γ : Scope} : Pattern k Γ → Value k → Option (Environment Value Γ)
  | .variable _, row => (variableOf row).map fun x => (x, ())

/-- Interpretation of the solver's side-effect-free expressions. -/
abbrev meaning : Meaning language where
  Value := Value
  index := id
  test := id
  boolean := id
  bound := id
  constant := fun | .zero => 0
  unary := unary
  binary := binary
  invoke := make
  select := select
  collect := Empty.elim
  elements := Empty.elim

/-- The mutable receiver always gets the returned state before the
enclosing block inspects the answer or propagates an error. -/
def act (lib : Library) : {Γ : Scope} → {k : Option Kind} → Effect Γ k → Environment Value Γ →
    Option (Output Value k × Environment Value Γ)
  | _, _, .find d v, env => do
    let s := d.get env
    let (root, t) ← lib.find s.arena.table (← v.eval meaning env)
    return (root, d.set { s with arena.table := t } env)
  | _, _, .resolve d ns t, env => do
    let s := d.get env
    let (ty, a) ← lib.resolve s.arena (← ns.eval meaning env) (← t.eval meaning env)
    return (ty, d.set { s with arena := a } env)
  | _, _, .union d x y, env => do
    let s := d.get env
    let (result, a) ← lib.union s.arena (← x.eval meaning env) (← y.eval meaning env)
    return (result, d.set { s with arena := a } env)
  | _, _, .occurs d ns v t, env => do
    let (result, s) ← lib.occurs (d.get env) (← ns.eval meaning env) (← v.eval meaning env)
      (← t.eval meaning env)
    return (result, d.set s env)
  | _, _, .setSlot d i slot, env => do
    let s := d.get env
    let post ← lib.setSlot s.arena.table (← i.eval meaning env) (← slot.eval meaning env)
    return ((), d.set { s with arena.table := post } env)

/-- Failure payloads are propagated independently of the callee's effects. -/
abbrev runtime (lib : Library) : Runtime actions where
  toMeaning := meaning
  items := Empty.elim
  payload := fun
    | .reason, .ok () => none
    | .reason, .error e => some e
  act := act lib

end Blood.Compiler.Infer.Solver
