import Blood.Compiler.Own.Vacancies.Program.Language
import Blood.Compiler.Signature.Vector.Meaning

namespace Blood.Compiler.Own.Vacancies.Program
open Prove.Source (Environment)
open Prove.Source.Typed (Meaning)
open Prove.Source.Typed.Control (Runtime Output)
open Signature.Vector (appendOne)

/-- The four function results are partial until their source bodies are linked. -/
structure Imports where
  /-- Same witness key. -/
  same : Row → Row → Option Bool := fun _ _ => none
  /-- Same slot. -/
  slot : Row → Id → List ValueId → Option Bool := fun _ _ _ => none
  /-- Path at a place. -/
  path : List Binding → List Id → Nat → Option Id := fun _ _ _ => none
  /-- Index value identities of the place. -/
  indices : List Binding → List ValueId → Nat → Option (List ValueId) := fun _ _ _ => none

/-- Materialize literal values. -/
def literal {k : Kind} : Const k → Value k
  | .zero => 0
  | .flag b => b
  | .values => []
  | .rows => []

/-- Field selection and collection operations. -/
def unary {a b : Kind} : Unary a b → Value a → Option (Value b)
  | .neg, x => some (!x)
  | .path, x => some x.key.slot.path
  | .loan, x => some x.key.guardLoan
  | .op, x => some x.key.takeOp
  | .indices, x => some x.key.slot.indices
  | .maybe, x => some x.maybe
  | .clone, x | .copy, x => some x
  | .count, x | .length, x => some x.length
  | .places, x => some x
  | .placeIndex, x | .tempIndex, x | .pathIndex, x => some x
  | .cfgPath, x => some x.path
  | .steps, x => some x.place.steps
  | .mapping, x | .temps, x | .current, x | .blocks, x => some x

/-- Read a column or compare two values. A missing row propagates. -/
def binary {a b c : Kind} : Binary a b c → Value a → Value b → Option (Value c)
  | .eq .path, a, b | .eq .size, a, b | .eq .loan, a, b
  | .eq .op, a, b | .eq .values, a, b => some (a == b)
  | .gt, a, b => some (decide (a > b))
  | .viewPlace, xs, i | .place, xs, i | .path, xs, i | .index, xs, i
  | .block, xs, i | .witness, xs, i => xs[i]?

/-- Input order, including the distinct loan and operation ordinal types. -/
def invoke (lib : Imports) {Γ : Scope} {k : Kind} :
    Call Γ k → Environment Value Γ → Option (Value k)
  | .same, (a, b, ()) => lib.same a b
  | .slot, (v, p, xs, ()) => lib.slot v p xs
  | .path, (g, d, p, ()) => lib.path g d p
  | .indices, (g, m, p, ()) => lib.indices g m p
  | .make, (p, loan, op, xs, flag, ()) => some ⟨⟨⟨p, xs⟩, loan, op⟩, flag⟩

/-- Only an element projection contributes an index. -/
def select {k : Kind} {Γ : Scope} :
    Pattern k Γ → Value k → Option (Environment Value Γ)
  | .element, .index i => some (i, ())
  | .element, .field _ | .element, .deref | .element, .payload .. | .element, .unionField _ => none

/-- Values and argument conventions shared by all six declarations. -/
abbrev meaning (lib : Imports) : Meaning language where
  Value := Value
  test := id
  boolean := id
  index := id
  bound := id
  constant := literal
  unary := unary
  binary := binary
  invoke := invoke lib
  select := select
  collect := fun | .rows, xs | .steps, xs => xs
  elements := fun | .rows, xs | .steps, xs => xs

/-- An indexed operation must find its block. Updating it leaves all
other blocks unchanged. -/
def modifyBlock (slabs : List (List Row)) (b : Nat)
    (change : List Row → Option (List Row)) : Option (List (List Row)) := do
  let old ← slabs[b]?
  let updated ← change old
  return slabs.set b updated

/-- Indexed field updates must also find the row. -/
def setFlag (xs : List Row) (i : Nat) (v : Bool) : Option (List Row) := do
  let row ← xs[i]?
  return xs.set i { row with maybe := v }

/-- All pushes use the same checked length rule as the signature code. -/
def act (lib : Imports) : {Γ : Scope} → {k : Option Kind} →
    Write Γ k → Environment Value Γ → Option (Output Value k × Environment Value Γ)
  | _, _, .pushValue dst x, env => do
    let value ← x.eval (meaning lib) env
    let xs ← appendOne (dst.get env) value
    return ((), dst.set xs env)
  | _, _, .pushRow dst x, env => do
    let value ← x.eval (meaning lib) env
    let xs ← appendOne (dst.get env) value
    return ((), dst.set xs env)
  | _, _, .replace dst xs, env => do
    let values ← xs.eval (meaning lib) env
    return ((), dst.set values env)
  | _, _, .append dst block x, env => do
    let b ← block.eval (meaning lib) env
    let value ← x.eval (meaning lib) env
    let slabs ← modifyBlock (dst.get env) b (appendOne · value)
    return ((), dst.set slabs env)
  | _, _, .mark dst block index v, env => do
    let b ← block.eval (meaning lib) env
    let i ← index.eval (meaning lib) env
    let flag ← v.eval (meaning lib) env
    let slabs ← modifyBlock (dst.get env) b (setFlag · i flag)
    return ((), dst.set slabs env)

/-- Run sized and collection loops without any clock or recursion assumptions. -/
abbrev runtime (lib : Imports) : Runtime actions where
  toMeaning := meaning lib
  items := fun | .rows, xs | .steps, xs => xs
  payload := Empty.elim
  act := act lib

end Blood.Compiler.Own.Vacancies.Program
