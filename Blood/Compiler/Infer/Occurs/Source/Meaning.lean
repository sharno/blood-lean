import Blood.Compiler.Infer.Occurs.Source.Language

namespace Blood.Compiler.Infer.Occurs.Source
open Prove.Source (Environment)
open Prove.Source.Typed (Meaning)

/-- The independent declarations called by occurs. -/
structure Library where
  /-- Root lookup and compression. -/
  find : Table → Var → Option (Var × Table)
  /-- Resolution on the shared inference and type arenas. -/
  resolve : Arena → List Ty → TypeId → Option (TypeId × Arena)
  /-- Enumerate one child, distinguishing absence from a failed call. -/
  child : Ty → Nat → Option (Option Nat)

/-- Contracts previously established by interpreting all three callees. -/
structure Implements (lib : Library) : Prop where
  /-- Lookup post-state, even for short tables. -/
  find : ∀ t v, lib.find t v = some (t.find v)
  /-- The physical hop count must fit. -/
  resolve : ∀ a nodes id, nodes.length + a.table.rows.slots.length < 2^64 →
    lib.resolve a nodes id = some (a.resolve nodes id)
  /-- Child lookup is exact for every index of every constructor. -/
  child : ∀ row i, lib.child row i = some row.children[i]?

/-- Column and ordinal projections. -/
def unary {a b : Kind} : Unary a b → Value a → Option (Value b)
  | .index, t => some t.index
  | .nodes, xs => some xs
  | .length, xs => some xs.length
  | .gen, s => some s.scratch.gen
  | .seen, s => some s.scratch.seen
  | .work, s => some s.scratch.work

/-- Generation wraps deliberately. Ordinary additions are checked. -/
def binary (lib : Library) {a b c : Kind} : Binary a b c → Value a → Value b → Option (Value c)
  | .get, xs, i => xs[i]?
  | .eq, i, j => some (decide (i = j))
  | .lt, i, j => some (decide (i < j))
  | .ge, i, j => some (decide (i ≥ j))
  | .add, i, j => if i+j < 2^64 then some (i+j) else none
  | .wrap, i, j => some (i+j)
  | .same, i, j => some (decide (i = j))
  | .ne, i, j => some (decide (i ≠ j))
  | .child, row, i => (lib.child row i).map (Option.map TypeId.mk)

/-- Read the variable id or optional child into the branch's scope. -/
def select {a : Kind} {Γ : Scope} : Pattern a Γ → Value a → Option (Environment Value Γ)
  | .variable _, row => (variableOf row).map fun v => (v, ())
  | .absent, none => some ()
  | .absent, some _ => none
  | .present, some t => some (t, ())
  | .present, none => none

/-- Pure term evaluation. -/
abbrev meaning (lib : Library) : Meaning language where
  Value := Value
  test := id
  boolean := id
  index := id
  bound := id
  constant := fun
    | .no => false
    | .yes => true
    | .zero => 0
    | .one => 1
    | .clear => 0
    | .start => 1
  unary := unary
  binary := binary lib
  invoke := Empty.elim
  select := select
  collect := Empty.elim
  elements := Empty.elim

end Blood.Compiler.Infer.Occurs.Source
