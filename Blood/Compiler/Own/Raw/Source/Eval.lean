import Blood.Compiler.Own.Raw.Source.Effect

namespace Blood.Compiler.Own.Raw.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Overlap (Key)
open Intern (Base base)
open Surface (Expr)

/-- Read the selected vector. -/
def Column.get (s : Slots) : Column → List UInt32
  | .locals => s.locals
  | .temps => s.temps

/-- Replace only the selected column. -/
def Column.put (s : Slots) (xs : List UInt32) : Column → Slots
  | .locals => { s with locals := xs }
  | .temps => { s with temps := xs }

/-- The vector contract of compiler.grow_to. Capacity reservation does
not change the contents. -/
def growTo (xs : List UInt32) (n : Nat) (fill : UInt32) : List UInt32 :=
  xs ++ List.replicate (n - xs.length) fill

/-- The tail of a let or match branch regains the old lexical scope,
keeping successful changes to the outer bindings. -/
abbrev Env := Environment Value

/-- All effect operands are evaluated against the prior environment.
In particular, get_cloned and all vector accesses can fail independently. -/
def Effect.run (lookup : Lookup) {Γ : language.Scope} : Effect Γ → Env Γ → Option (Env Γ)
  | .seq first next, s => (first.run lookup s).bind (next.run lookup)
  | .bind _ init tail, s => do
    let v ← init.eval (meaning lookup) s
    return (← tail.run lookup (v, s)).2
  | .byRoot x l t a, s => do
    match ← x.eval (meaning lookup) s with
    | .local i => return (← l.run lookup (i, s)).2
    | .temp i => return (← t.run lookup (i, s)).2
    | .arena _ => a.run lookup s
  | .grow dst col need fill, s => do
    let state := dst.get s
    let n ← need.eval (meaning lookup) s
    let v ← fill.eval (meaning lookup) s
    let xs := growTo (col.get state.slots) n v
    return dst.set { state with slots := col.put state.slots xs } s
  | .slot dst col i raw, s => do
    let state := dst.get s
    let xs := col.get state.slots
    let idx ← i.eval (meaning lookup) s
    let v ← raw.eval (meaning lookup) s
    guard (idx < xs.length)
    return dst.set { state with slots := col.put state.slots (xs.set idx v) } s
  | .arena dst raw, s => do
    let state := dst.get s
    let v ← raw.eval (meaning lookup) s
    return dst.set { state with slots := { state.slots with arena := v } } s
  | .pushPath dst p, s => do
    let state := dst.get s
    let value ← p.eval lookup s
    return dst.set { state with paths := state.paths ++ [value] } s
  | .pushList dst xs, s => do
    let state := dst.get s
    let ids ← xs.eval (meaning lookup) s
    return dst.set { state with lists := state.lists ++ [ids] } s
  | .pushRoot dst i, s => do
    let state := dst.get s
    let id ← i.eval (meaning lookup) s
    return dst.set { state with roots := state.roots ++ [id] } s
  | .insert dst k i, s => do
    let state := dst.get s
    let key ← k.eval (meaning lookup) s
    let id ← i.eval (meaning lookup) s
    return dst.set { state with children := putEdge state.children key id } s
  | .pushChild dst i id, s => do
    let state := dst.get s
    let idx ← i.eval (meaning lookup) s
    let xs ← state.lists[idx]?
    let value ← id.eval (meaning lookup) s
    return dst.set { state with lists := state.lists.set idx (xs ++ [value]) } s
  | .append dst xs, s => do
    return dst.set (dst.get s ++ (← xs.eval (meaning lookup) s)) s
  | .push dst x, s => do
    return dst.set (dst.get s ++ [← x.eval (meaning lookup) s]) s

/-- Return both effects and value. No state in the miss path can affect
a cache hit. The name bound by the option pattern exists only on success. -/
def Body.run (lookup : Lookup) {Γ : language.Scope} :
    Body Γ → Env Γ → Option (Env Γ × Id)
  | .result x, s => do return (s, ← x.eval (meaning lookup) s)
  | .hit test x tail, s => do
    match ← test.eval (meaning lookup) s with
    | some v => return (s, ← x.eval (meaning lookup) (v, s))
    | none => tail.run lookup s
  | .bind _ _ init tail, s => do
    let v ← init.eval (meaning lookup) s
    let (after, id) ← tail.run lookup (v, s)
    return (after.2, id)
  | .act change tail, s => (change.run lookup s).bind (tail.run lookup)

/-- A mutable source declaration with a single exclusive tree argument,
followed by read-only arguments that are discarded on return. -/
structure Function (Γ : language.Scope) where
  /-- Function name. -/
  name : String
  /-- Complete body. -/
  body : Body (("tree", .mutTree) :: Γ)

variable {Γ : language.Scope}

/-- Every parameter type and the explicit return type are checked. -/
def Function.erase (f : Function Γ) : Surface.Function :=
  ⟨.priv, f.name, ("tree", spell .mutTree) :: Γ.map (fun p => (p.1, spell p.2)),
    spell .pathId, f.body.erase⟩

/-- Project out the updated tree and result id. -/
def Function.run (f : Function Γ) (lookup : Lookup) (t : State) (args : Env Γ) :
    Option Answer :=
  (f.body.run lookup (t, args)).map fun (env, id) => ⟨env.1, id⟩

/-- Execute only if the complete signature and all commands parse exactly. -/
def Function.checked (f : Function Γ) (text : String) (lookup : Lookup) (t : State)
    (args : Env Γ) : Option Answer :=
  if Surface.parse text = some f.erase then f.run lookup t args else none

/-- Bind a write to the specific exclusive argument in scope. -/
def tree {Γ : language.Scope}
    (ok : (resolve "tree" Kind.mutTree Γ).isSome = true := by decide) : TreeRef Γ :=
  (resolve "tree" Kind.mutTree Γ).get ok

end Blood.Compiler.Own.Raw.Source
