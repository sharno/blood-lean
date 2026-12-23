import Blood.Compiler.Own.Raw.Source.Spelling

namespace Blood.Compiler.Own.Raw.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Overlap (Key)
open Intern (Base base)
open Surface (Expr)

/-- A linked own_path_root_opt call. Failure differs from a valid miss. -/
abbrev Lookup := State → Root → Option (Option Id)

/-- Only the path and root data represented by the pinned expressions. -/
def literal {k : Kind} : Const k → Value k
  | .missing => missing
  | .zero => 0
  | .one | .one64 => 1
  | .no => false
  | .steps | .ids => []
  | .none | .absent => none

/-- Extensional vector operations, assuming successful allocation. The
ordinal_word contract checks that narrowing does not discard high bits. -/
def unary {a b : Kind} : Unary a b → Value a → Option (Value b)
  | .localIndex, x | .tempIndex, x => some x
  | .index, x => some x.index
  | .locals, x => some x.slots.locals
  | .temps, x => some x.slots.temps
  | .arena, x => some x.slots.arena
  | .slotLen, xs => some xs.length
  | .wide, x => some x.toNat
  | .narrow, x => some (UInt32.ofNat x)
  | .ordinal, x => if x < 2^32 then some ⟨x⟩ else none
  | .someId, x | .parent, x => some (some x)
  | .paths, x => some x.paths
  | .edges, x => some x.children
  | .count, xs => some xs.length
  | .steps, x => some x.steps
  | .length, xs => some xs.length
  | .reserve, _ => some []
  | .root, x => some x.root
  | .element, x => some x.element
  | .deref, x => some x.deref
  | .linear, x => some x.linear
  | .linearEnum, x => some x.linearEnum

/-- In-bounds access and successful imports are necessary to return. -/
def binary (lookup : Lookup) {a b c : Kind} : Binary a b c → Value a → Value b → Option (Value c)
  | .equal, x, y => some (decide (x = y))
  | .lt, x, y => some (decide (x < y))
  | .add, x, y => if x + y < 2^64 then some (x + y) else none
  | .get, xs, i => xs[i]?
  | .path, xs, i => xs[i]?
  | .lookup, t, r => lookup t r
  | .cloned, map, k => some (map k)
  | .pair, up, x => some ⟨up, x⟩

/-- A pattern can fail without poisoning the rest of a match. -/
def select {k : Kind} {Δ : language.Scope} :
    Pattern k Δ → Value k → Option (Environment Value Δ)
  | .local, .local i | .temp, .temp i => some (i, ())
  | .arena, .arena _ => some ()
  | .element, .index () | .deref, .deref => some ()
  | .hit, some i => some (i, ())
  | .local, .temp _ | .local, .arena _ | .temp, .local _ | .temp, .arena _
  | .arena, .temp _ | .arena, .local _ | .hit, none => none
  | .element, .field _ | .element, .payload .. | .element, .unionField _ | .element, .deref
  | .deref, .field _ | .deref, .payload .. | .deref, .unionField _ | .deref, .index () => none

/-- The only imported pure function is root lookup. -/
abbrev meaning (lookup : Lookup) : Meaning language where
  Value := Value
  invoke := Empty.elim
  test := id
  boolean := id
  bound := id
  index := id
  constant := literal
  unary := unary
  binary := binary lookup
  collect := Empty.elim
  elements := Empty.elim
  select := select

/-- Use an unavailable import during interpretation of a leaf function. -/
def unavailable : Lookup := fun _ _ => none

/-- Embedded expressions and their scopes. -/
abbrev Term := Prove.Source.Typed.Term language

/-- Reference a variable by resolved name and type. -/
def read {Γ : language.Scope} {k : Kind} (name : String)
    (ok : (resolve name k Γ).isSome = true := by decide) : Term Γ k :=
  .var ((resolve name k Γ).get ok)

end Blood.Compiler.Own.Raw.Source
