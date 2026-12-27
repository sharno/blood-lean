import Blood.Compiler.Infer.Intern.Source.Types

namespace Blood.Compiler.Infer.Intern.Source
open Prove.Source (Environment Ref)
open Prove.Source.Typed (Language Meaning)

private def method (x : Surface.Expr) (name : String) : Surface.Expr :=
  .call (.field x name) .nil

private def option (type : String) : Surface.Expr :=
  .specialize "Option" (.named type)

private def someOf (head x : Surface.Expr) : Surface.Expr :=
  .call (.field head "Some") (.cons x .nil)

/-- Source spelling distinguishes the two Option widths, the two
integer conversions and the qualified receiver of every call. -/
abbrev language : Language where
  Kind := Kind
  spell := spell
  truth := .bool
  size := .size
  Const := Literal
  Unary := Unary
  Binary := Binary
  Call := Make
  name := fun | .empty => "TypeInterner" | .probe => "ty_ix_probe"
  recordHead := fun | .empty => some (.var "TypeInterner") | .probe => none
  Pattern := Pattern
  constant := fun
    | .num n => .number (toString n)
    | .bool b => .var (if b then "true" else "false")
    | .limit => .var "TY_INTERN_LINEAR_LIMIT"
    | .hashes | .buckets => .vector .nil
    | .vacant => .field (option "u32") "None"
    | .absent => .field (option "u64") "None"
  unary := fun
    | .nodes, t => .field t "nodes"
    | .hashes, ix => .field ix "hashes"
    | .buckets, ix => .field ix "buckets"
    | .indexed, ix => .field ix "indexed"
    | .length, x | .count, x | .capacity, x => method x "len"
    | .clone, x => method x "clone"
    | .hash, x => .call (.var "ty_node_hash") (.cons x .nil)
    | .widen, x => method x "to_u64"
    | .narrow, x => method x "to_u32"
    | .ordinal, x => .call (.field (.var "Ordinal") "of") (.cons x .nil)
    | .occupied, x | .present, x => someOf (.var "Option") x
    | .explicit, x => someOf (option "u64") x
  binary := fun
    | .plus, x, y => .binary .add x y
    | .minus, x, y => .binary .sub x y
    | .times, x, y => .binary .mul x y
    | .mask, x, y | .home, x, y => .binary .bitAnd x y
    | .eq, x, y | .same, x, y | .cached, x, y => .binary .eq x y
    | .gt, x, y => .binary .gt x y
    | .lt, x, y => .binary .lt x y
    | .row, x, i | .hash, x, i | .slot, x, i => .index x i
    | .filled, n, x => .call (.field (.var "Vec") "filled") (.cons n (.cons x .nil))
    | .pair, x, y => .pair x y
    | .find, xs, x => .call (.var "ty_ix_find_linear") (.cons xs (.cons x .nil))
  pattern := fun
    | .gap => .field (.var "Option") "None"
    | .candidate => someOf (.var "Option") (.var "cand")
    | .found n => someOf (.var "Option") (.var n)
    | .pair => .pair (.var "found") (.var "slot")

/-- Expressions have well-scoped names and inferred operand types. -/
abbrev Term := Prove.Source.Typed.Term language

/-- Resolve a binding with a fixed source name. -/
def ref {Γ : Scope} (n : String) (k : Kind)
    (ok : (Prove.Source.resolve n k Γ).isSome = true := by rfl) : Ref n k Γ :=
  (Prove.Source.resolve n k Γ).get ok

/-- Resolve a binding at the expected type. -/
def read {Γ : Scope} {k : Kind} (n : String)
    (ok : (Prove.Source.resolve n k Γ).isSome = true := by rfl) : Term Γ k :=
  .var (ref n k ok)

/-- Arithmetic in counters and the load comparison may not overflow. -/
def word (n : Nat) : Option Nat := if n < 2^64 then some n else none

/-- Every candidate must fit in the slot's 32-bit payload. -/
def narrow (n : Nat) : Option TypeId := if n < 2^32 then some ⟨n⟩ else none

/-- A probe returns an optional physical ID and a slot. -/
def answer (found : Option TypeId) (i : Nat) : Answer :=
  match found with
  | none => .gap i
  | some id => .found i id

/-- No missing candidate is interpreted as an out-of-bounds access. -/
def select {k : Kind} {Δ : Scope} : Pattern k Δ → Value k → Option (Environment Value Δ)
  | .gap, none => some ()
  | .gap, some _ => none
  | .candidate, none => none
  | .candidate, some c => some (c, ())
  | .found _, none => none
  | .found _, some id => some (id.index, ())
  | .pair, a => some (a.id, a.slot, ())

/-- All indexing operations use the physical vectors. -/
abbrev meaning (lib : Library) : Meaning language where
  Value := Value
  test := id
  boolean := id
  bound := id
  index := id
  constant := fun
    | .num n => n
    | .bool b => b
    | .limit => linearLimit
    | .hashes | .buckets => []
    | .vacant | .absent => none
  unary := fun
    | .nodes, ns => some ns
    | .hashes, ix => some ix.hashes
    | .buckets, ix => some ix.buckets
    | .indexed, ix => some ix.indexed
    | .length, xs | .count, xs | .capacity, xs => some xs.length
    | .clone, x => some x
    | .hash, x => some (lib.hash x)
    | .widen, id => some id.index
    | .narrow, i | .ordinal, i => narrow i
    | .occupied, c => some (some c)
    | .present, i | .explicit, i => some (some ⟨i⟩)
  binary := fun
    | .plus, x, y => word (x + y)
    | .minus, x, y => if y ≤ x then some (x - y) else none
    | .times, x, y => word (x * y)
    | .mask, x, y => some (x &&& y)
    | .home, h, y => some (h.toNat &&& y)
    | .eq, x, y => some (decide (x = y))
    | .same, x, y => some (decide (x = y))
    | .cached, x, y => some (decide (x = y))
    | .gt, x, y => some (decide (x > y))
    | .lt, x, y => some (decide (x < y))
    | .row, xs, i => xs[i]?
    | .hash, xs, i => xs[i]?
    | .slot, xs, i => xs[i]?
    | .filled, n, x => some (List.replicate n x)
    | .pair, x, i => some (answer x i)
    | .find, xs, x => lib.find xs x
  invoke := fun
    | .empty, () => some empty
    | .probe, (ns, ix, row, h, ()) => lib.probe ns ix ⟨row, h⟩
  select := select
  collect := Empty.elim
  elements := Empty.elim

end Blood.Compiler.Infer.Intern.Source
