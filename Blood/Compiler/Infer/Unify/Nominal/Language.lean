import Blood.Compiler.Infer.Unify.Nominal.Model
import Blood.Prove.Source.Typed.Control.Eval

namespace Blood.Compiler.Infer.Unify.Nominal
open Prove.Source (Environment)
open Prove.Source.Typed (Language Meaning)
open Prove.Source.Typed.Control (Actions Runtime)

/-- Types observed by the four functions in ir/sig.blood. -/
inductive Kind where
  /-- The environment for this body. -/
  | env
  /-- Qualified reference in the body. -/
  | path
  /-- A u32 row identifier, slot or length. -/
  | word
  /-- A u64 vector offset or length. -/
  | size
  /-- A dependency row with optional entries. -/
  | edges
  /-- A successful call can still return an absent row. -/
  | maybe
  /-- Predicate result. -/
  | bool
deriving DecidableEq

/-- Source declarations, in lexical order. -/
abbrev Scope := List (String × Kind)

/-- Natural numbers suffice for widening, comparisons and in-bounds indexing. -/
abbrev Value : Kind → Type
  | .env => Table
  | .path => Types.Path
  | .word | .size => Nat
  | .edges => List (Option Nat)
  | .maybe => Option Nat
  | .bool => Bool

/-- Both indices and the empty option are typed by their context. -/
inductive Literal : Kind → Type where
  /-- First position. -/
  | zero : Literal .size
  /-- First position after the head. -/
  | one : Literal .size
  /-- No signature found. -/
  | missing : Literal .maybe

/-- Read only the fields consulted by the source. -/
inductive Unary : Kind → Kind → Type where
  /-- Number of signatures stored directly. -/
  | owned : Unary .env .size
  /-- Size of the shared-pool mapping. -/
  | mapped : Unary .env .size
  /-- Number of first-slot entries. -/
  | slots : Unary .env .size
  /-- Number of dependency rows. -/
  | rows : Unary .env .size
  /-- Length of the logical-length vector. -/
  | lengths : Unary .env .size
  /-- Physical length of one dependency row. -/
  | width : Unary .edges .size
  /-- Number of path components. -/
  | depth : Unary .path .size
  /-- Whether the path crosses a forwarding boundary. -/
  | forwarded : Unary .path .bool
  /-- Lossless zero extension. -/
  | widen : Unary .word .size
  /-- Call the bound method on the environment. -/
  | count : Unary .env .size

/-- Every read fails outside its physical vector. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Length equality. -/
  | eq : Binary .size .size .bool
  /-- Strict upper bound. -/
  | lt : Binary .size .size .bool
  /-- At or above a bound. -/
  | ge : Binary .size .size .bool
  /-- Select the row for a first slot. -/
  | root : Binary .env .size .word
  /-- Logical length of an edge row. -/
  | limit : Binary .env .size .word
  /-- Physical edge row. -/
  | row : Binary .env .size .edges
  /-- One optional dependency. -/
  | edge : Binary .edges .size .maybe
  /-- Slot at a position in the path. -/
  | component : Binary .path .size .word

/-- The two free functions and the option constructor. -/
inductive Make : Scope → Kind → Type where
  /-- Follow one dependency. -/
  | hop : Make [("env", .env), ("row", .word), ("slot", .size)] .maybe
  /-- Resolve the suffix of a path. -/
  | walk : Make [("env", .env), ("start", .word), ("path", .path), ("skip", .size)] .maybe
  /-- Return a present row. -/
  | found : Make [("value", .word)] .maybe

/-- The final bound check binds the contained row. -/
inductive Pattern : Kind → Scope → Type where
  /-- Named field spelling in an is-pattern. -/
  | found : Pattern .maybe [("value", .word)]

private def lengthOf (x : Surface.Expr) (field : String) : Surface.Expr :=
  .call (.field (.field x field) "len") .nil

/-- Typed operations and their concrete surface expressions. -/
abbrev language : Language where
  Kind := Kind
  spell := fun
    | .env => .named "Sigs"
    | .path => .named "SlotPath"
    | .word => .named "u32"
    | .size => .named "u64"
    | .edges => .app "Vec" (.app "Option" (.named "u32"))
    | .maybe => .app "Option" (.named "u32")
    | .bool => .named "bool"
  truth := .bool
  size := .size
  Const := Literal
  Unary := Unary
  Binary := Binary
  Call := Make
  name := fun
    | .hop => "sig_hop"
    | .walk => "sig_walk"
    | .found => "Some"
  recordHead := fun
    | .hop | .walk => none
    | .found => some (.field (.specialize "Option" (.named "u32")) "Some")
  Pattern := Pattern
  pattern := fun
    | .found => .record (.field (.var "Option") "Some") (.cons "value" (.var "value") .nil)
  constant := fun
    | .zero => .number "0"
    | .one => .number "1"
    | .missing => .field (.specialize "Option" (.named "u32")) "None"
  unary := fun
    | .owned, x => lengthOf x "sigs"
    | .mapped, x => lengthOf x "row_map"
    | .slots, x => lengthOf x "slot"
    | .rows, x => lengthOf x "edges"
    | .lengths, x => lengthOf x "edge_lens"
    | .width, x => .call (.field x "len") .nil
    | .depth, x => lengthOf x "slots"
    | .forwarded, x => .field x "forwarded"
    | .widen, x => .call (.field x "to_u64") .nil
    | .count, x => .call (.field x "sig_count") .nil
  binary := fun
    | .eq, x, y => .binary .eq x y
    | .lt, x, y => .binary .lt x y
    | .ge, x, y => .binary .ge x y
    | .root, x, y => .index (.field x "slot") y
    | .limit, x, y => .index (.field x "edge_lens") y
    | .row, x, y => .index (.field x "edges") y
    | .edge, x, y => .index x y
    | .component, x, y => .index (.field x "slots") y

/-- Separate checked imports from the local interpreter. The outer
option tracks execution failure, distinct from a missing dependency. -/
structure Library where
  /-- Signature count. -/
  count : Table → Option Nat
  /-- One step. -/
  hop : Table → Nat → Nat → Option (Option Nat)
  /-- A suffix. -/
  walk : Table → Nat → Types.Path → Nat → Option (Option Nat)

/-- The specification of each import. -/
def imports : Library where
  count s := some s.count
  hop s r j := some (s.hop r j)
  walk s r p i := some (s.walk r p i)

/-- Actual arguments are passed in lexical order. -/
def call (lib : Library) {Γ : Scope} {k : Kind} : Make Γ k → Environment Value Γ → Option (Value k)
  | .hop, (s, r, j, ()) => lib.hop s r j
  | .walk, (s, r, p, i, ()) => lib.walk s r p i
  | .found, (r, ()) => some (some r)

/-- Partial vector reads never supply a made-up value. -/
abbrev meaning (lib : Library) : Meaning language where
  Value := Value
  test := id
  boolean := id
  bound := id
  index := id
  constant := fun
    | .zero => 0
    | .one => 1
    | .missing => none
  unary := fun
    | .owned, s => some s.owned
    | .mapped, s => some s.mapped
    | .slots, s => some s.slot.length
    | .rows, s => some s.edges.length
    | .lengths, s => some s.lengths.length
    | .width, xs => some xs.length
    | .depth, p => some p.slots.length
    | .forwarded, p => some p.forwarded
    | .widen, x => some x
    | .count, s => lib.count s
  binary := fun
    | .eq, x, y => some (decide (x = y))
    | .lt, x, y => some (decide (x < y))
    | .ge, x, y => some (decide (x ≥ y))
    | .root, s, i => s.slot[i]?
    | .limit, s, i => s.lengths[i]?
    | .row, s, i => s.edges[i]?
    | .edge, xs, i => xs[i]?
    | .component, p, i => p.slots[i]?
  invoke := call lib
  select := fun
    | .found, x => x.map (·, ())
  collect := Empty.elim
  elements := Empty.elim

/-- The only optional extraction unwraps u32. -/
inductive Optional : Kind → Kind → Type where
  /-- Payload of the hop result. -/
  | word : Optional .maybe .word

/-- No mutations escape the function. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := Optional
  Op := fun _ _ => Empty
  erase := Empty.elim

/-- Mutable local execution with explicit imports. -/
abbrev runtime (lib : Library) : Runtime actions where
  toMeaning := meaning lib
  items := Empty.elim
  payload := fun | .word, x => x
  act := Empty.elim

/-- Expressions of the signature module. -/
abbrev Term := Prove.Source.Typed.Term language

/-- Require a successful name lookup at the expected type. -/
def read {Γ : Scope} {k : Kind} (n : String)
    (ok : (Prove.Source.resolve n k Γ).isSome = true := by rfl) : Term Γ k :=
  .var ((Prove.Source.resolve n k Γ).get ok)

end Blood.Compiler.Infer.Unify.Nominal
