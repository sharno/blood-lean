import Blood.Compiler.Infer.Trail.Language
import Blood.Compiler.Signature.Vector.Meaning

namespace Blood.Compiler.Infer.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Meaning)
open Prove.Source.Typed.Control (Actions Runtime Output)
open Signature.Vector (appendOne)

/-- Every write names a resolved mutable table, even under local bindings. -/
abbrev Dest (Γ : Scope) := Ref "inf" Kind.table Γ

/-- The shared vector actions and one procedure import. -/
inductive Write : Scope → Option Kind → Type where
  /-- Append to a column in vector order. -/
  | push {Γ k} (dst : Dest Γ) (c : Column k) (x : Term Γ k) : Write Γ none
  /-- Truncate the suffix of a column. -/
  | cut {Γ k} (dst : Dest Γ) (c : Column k) (n : Term Γ .size) : Write Γ none
  /-- Replace at a checked column index. -/
  | set {Γ k} (dst : Dest Γ) (c : Column k) (i : Term Γ .size) (x : Term Γ k) : Write Γ none
  /-- Delegate the mark-stack operation to the parsed helper. -/
  | close {Γ} (dst : Dest Γ) : Write Γ none
  /-- Lookup may compress links in the table but cannot change the catalog. -/
  | find {Γ} (dst : Ref "inf" Kind.arena Γ) (v : Term Γ .uvar) : Write Γ (some .uvar)

/-- The name of the field comes from the very column used at run time. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := fun _ _ => Empty
  Op := Write
  erase := fun
    | .push _ c x =>
      .call (.field (.field (.var "inf") c.name) "push") (.cons x.erase .nil)
    | .cut _ c n =>
      .call (.field (.field (.var "inf") c.name) "truncate") (.cons n.erase .nil)
    | .set _ c i x => .store (.index (.field (.var "inf") c.name) i.erase) x.erase
    | .close _ => .call (.var "infer_close_mark") (.cons (.byMut (.var "inf")) .nil)
    | .find _ v => .call (.field (.var "InferTable") "find")
        (.cons (.byMut (.var "inf")) (.cons v.erase .nil))

/-- Values of the primitive projection operations. -/
def unary {a b : Kind} : Unary a b → Value a → Option (Value b)
  | .column c, t => some (c.read t)
  | .len, xs => some xs.length
  | .trail, m => some m.trail
  | .index, e => some e.index
  | .slot, e => some e.prior.slot
  | .rank, e => some e.prior.rank
  | .varIndex, v => some v.index
  | .tyIndex, t => some t.index
  | .link, v => some (.link v)
  | .slots, a => some a.table.rows.slots
  | .tys, a => some a.tys
  | .origins, a => some a.origins
  | .nodes, xs => some xs

/-- Partial reads and a checked predecessor calculation. -/
def binary {a b c : Kind} : Binary a b c → Value a → Value b → Option (Value c)
  | .get, xs, i => xs[i]?
  | .eq, x, y => some (x == y)
  | .ne, x, y => some (x != y)
  | .gt, x, y => some (decide (x > y))
  | .sub, x, y => if y ≤ x then some (x - y) else none
  | .ge, x, y => some (decide (x ≥ y))
  | .add, x, y => if x + y < 2^64 then some (x + y) else none
  | .same, x, y => some (x == y)
  | .different, x, y => some (x != y)

/-- Each successful constructor test introduces just its named fields. -/
def select {k : Kind} {Γ : Scope} :
    Pattern k Γ → Value k → Option (Environment Value Γ)
  | .parent, .link p => some (p, ())
  | .parent, .unbound .. | .parent, .bound .. => none
  | .root, .unbound .. | .root, .bound .. => some ()
  | .root, .link _ => none
  | .bound, .bound t => some (t, ())
  | .bound, .unbound .. | .bound, .link _ => none
  | .unassigned, .unbound .. | .unassigned, .link _ => some ()
  | .unassigned, .bound .. => none
  | .infer, node => (variableOf node).map fun v => (v, ())
  | .anyNode, _ => some ()

/-- Rebuild record fields from the named actual arguments. -/
def make {Γ : Scope} {k : Kind} : Make Γ k → Environment Value Γ → Option (Value k)
  | .table, () => some Table.empty
  | .mark, (n, ()) => some ⟨n⟩
  | .undo, (i, s, r, ()) => some ⟨i, ⟨s, r⟩⟩

/-- Interpretation of the read-only part of the language. -/
abbrev meaning : Meaning language where
  Value := Value
  test := id
  boolean := id
  index := id
  bound := id
  constant := fun
    | .zero => 0
    | .one => 1
    | .zero64 => 0
    | .one64 => 1
  unary := unary
  binary := binary
  invoke := make
  select := select
  collect := Empty.elim
  elements := Empty.elim

/-- The helper is linked at the call site. -/
abbrev Close := Table → Option Table

/-- Lookup returns both the root and the post-compression table. -/
abbrev Lookup := Table → Var → Option (Var × Table)

/-- Evaluate operands first. Vector append observes the u64 capacity
check and assignment requires the slot to exist. -/
def act (close : Close) (lookup : Lookup) : {Γ : Scope} → {k : Option Kind} →
    Write Γ k → Environment Value Γ → Option (Output Value k × Environment Value Γ)
  | _, _, .push dst c x, env => do
    let t := dst.get env
    let xs ← appendOne (c.read t) (← x.eval meaning env)
    return ((), dst.set (c.write t xs) env)
  | _, _, .cut dst c n, env => do
    let t := dst.get env
    return ((), dst.set (c.write t ((c.read t).take (← n.eval meaning env))) env)
  | _, _, .set dst c index x, env => do
    let i ← index.eval meaning env
    let t := dst.get env
    let xs := c.read t
    if i < xs.length then return ((), dst.set (c.write t (xs.set i (← x.eval meaning env))) env)
    else none
  | _, _, .close dst, env => do
    let t ← close (dst.get env)
    return ((), dst.set t env)
  | _, _, .find dst v, env => do
    let a := dst.get env
    let (root, post) ← lookup a.table (← v.eval meaning env)
    return (root, dst.set { a with table := post } env)

/-- The rest of execution uses the common control interpreter. -/
abbrev runtime (close : Close) (lookup : Lookup := fun _ _ => none) : Runtime actions where
  toMeaning := meaning
  items := Empty.elim
  payload := Empty.elim
  act := act close lookup

/-- A routine with no imported procedure calls. -/
abbrev localRuntime := runtime fun _ => none

/-- Reference to the mutable table through nested lexical scopes. -/
def dest {Γ : Scope} (ok : (resolve "inf" Kind.table Γ).isSome = true := by rfl) : Dest Γ :=
  (resolve "inf" Kind.table Γ).get ok

/-- Resolved read in the current lexical scope. -/
def read {Γ : Scope} {k : Kind} (name : String)
    (ok : (resolve name k Γ).isSome = true := by rfl) : Term Γ k :=
  .var ((resolve name k Γ).get ok)

end Blood.Compiler.Infer.Program
