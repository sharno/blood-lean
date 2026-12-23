import Blood.Compiler.BIR.Stores.Language

namespace Blood.Compiler.BIR.Stores.Program
open Prove.Source (Environment)
open Prove.Source.Typed (Meaning)
open Overlap (Bir)

/-- Each dependency is unavailable until a checked body is supplied. -/
structure Imports where
  /-- Compiler projection type. -/
  proj : Bir → Option UInt32 := fun _ => none
  /-- Qualified call into the compiler namespace. -/
  place : List UInt32 → Place → Option UInt32 := fun _ _ => none
  /-- Read the classification table. -/
  linear : List UInt8 → UInt32 → Option UInt8 := fun _ _ => none
  /-- Construct the projected fault. -/
  fail : List UInt32 → UInt32 → UInt32 → Rule → Option Fault := fun _ _ _ _ => none
  /-- Return a validation result or an undefined operation. -/
  bound : List UInt32 → Nat → Nat → UInt32 → Nat → Option Result := fun _ _ _ _ _ => none

/-- Evaluate literals independently of their rendering. -/
def literal {k : Kind} : Const k → Value k
  | .zero => 0
  | .one => 1
  | .byte n => n
  | .rule r => r

/-- Field projections read exactly the columns represented at each type. -/
def unary {a b : Kind} : Unary a b → Value a → Option (Value b)
  | .steps, p => some p.steps
  | .root, p => some p.root
  | .length, xs | .count, xs => some xs.length
  | .widen, x => some x.toNat
  | .narrow, x => some x.toUInt32
  | .slots, x | .ty, x | .flags, x | .tags, x | .op, x => some x

/-- A subtraction certificate is lost on underflow. Calls and table reads
are partial, independent of the meaning of a Blood failure. -/
def binary (lib : Imports) {a b c : Kind} : Binary a b c → Value a → Value b → Option (Value c)
  | .same, x, y | .eq, x, y => some (x == y)
  | .lt, x, y => some (decide (x < y))
  | .ge, x, y => some (decide (x ≥ y))
  | .sub, x, y => if y ≤ x then some (x - y) else none
  | .slot, xs, i | .hop, xs, i | .flag, xs, i | .tag, xs, i => xs[i]?
  | .placeTy, f, p => lib.place f p

/-- The projected origin is unit. Its lookup is assumed total and the
reconstructed diagnostic does not observe its value. -/
def invoke (lib : Imports) {Γ : Scope} {k : Kind} :
    Call Γ k → Environment Value Γ → Option (Value k)
  | .proj, (s, ()) => lib.proj s
  | .linear, (xs, t, ()) => lib.linear xs t
  | .origin, _ => some ()
  | .make, (bi, ii, rule, (), ()) => some ⟨bi, ii, rule⟩
  | .fail, (f, bi, ii, rule, ()) => lib.fail f bi ii rule
  | .bound, (f, bi, ii, slot, ns, ()) => lib.bound f bi ii slot ns

/-- Grouped alternatives bind the same field. The index test itself binds
nothing, so no bounds or register comparison enters the guard. -/
def select {k : Kind} {Γ : Scope} :
    Pattern k Γ → Value k → Option (Environment Value Γ)
  | .field, .field _ t | .field, .unionField _ t | .field, .variant _ _ t => some (t, ())
  | .field, .index .. | .field, .deref .. => none
  | .elem, .index _ t _ | .elem, .deref t _ => some (t, ())
  | .elem, .field .. | .elem, .variant .. | .elem, .unionField .. => none
  | .projected, .projected => some ()
  | .projected, .other | .projected, .whole => none
  | .store, .store p => some (p, ())
  | .store, .other => none
  | .index, .index .. => some ()
  | .index, .field .. | .index, .variant .. | .index, .unionField .. | .index, .deref .. => none

/-- Operational interpretation for all declarations. -/
abbrev meaning (lib : Imports) : Meaning language where
  Value := Value
  test := id
  boolean := id
  index := id
  bound := id
  constant := literal
  unary := unary
  binary := binary lib
  invoke := invoke lib
  select := select
  collect := fun | .hops, xs => xs
  elements := fun | .hops, xs => xs

end Blood.Compiler.BIR.Stores.Program
