import Blood.Compiler.Own.Flow.Program.Language

namespace Blood.Compiler.Own.Flow.Program
open Overlap (Key)
open Raw (State)
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Routine Output Outcome)
open Surface (Expr)

/-- The imported body receives arguments in exact declaration order. -/
abbrev Calls := {Γ : Scope} → {k : Kind} → Call Γ k → Environment Value Γ → Option (Value k)

/-- Leaves have no available calls. -/
def empty : Calls := fun _ _ => none

/-- Typed literal values. -/
def literal {k : Kind} : Const k → Value k
  | .raw c => Raw.Source.literal c
  | .zero => 0
  | .yes => true
  | .storage => .storage
  | .view => .view

/-- All index conversions reuse the existing tree interpretation.
Ordinal construction rejects inputs outside the u32 range. -/
def unary {a b : Kind} : Unary a b → Value a → Option (Value b)
  | .raw op, x => Raw.Source.unary op x
  | .exact, i => some (.exact i)
  | .prefixOnly, i => some (.prefixOnly i)
  | .tree, d => some d.tree
  | .handles, d => some d.handles
  | .count, xs => some xs.length
  | .paths, t => some t.paths
  | .children, t => some t.children
  | .up, p => some p.up
  | .localId, x => if x < 2^32 then some x else none
  | .localRoot, x => some (.local x)
  | .clone, xs => some xs

/-- Vector reads may fail. A child-map miss is a successful query. -/
def binary (lib : Calls) {a b c : Kind} :
    Binary a b c → Value a → Value b → Option (Value c)
  | .raw op, x, y => Raw.Source.binary (fun t r => lib .rootOpt (t, r, ())) op x y
  | .step, steps, i => steps[i]?
  | .handle, handles, i => handles[i]?
  | .lookup, edges, key => some (edges key)
  | .same, x, y => some (decide (x = y))
  | .make tag, input, steps => some (tag.make ⟨input.toNat, steps⟩)

/-- Independent matches for each of the three HandleKind alternatives. -/
def select {k : Kind} {Δ : Scope} :
    Pattern k Δ → Value k → Option (Environment Value Δ)
  | .path, result => some (result.path, ())
  | .reference, .view | .reference, .mut | .reference, .slice => some ()
  | .reference, .storage | .reference, .callable => none
  | .view, .view => some ()
  | .view, .mut => none
  | .element, x => Raw.Source.select .element x
  | .present _, some i => some (i, ())
  | .present _, none => none

/-- Read-only operations over the compiler columns. -/
abbrev meaning (lib : Calls) : Meaning language where
  Value := Value
  test := id
  boolean := id
  index := id
  bound := id
  constant := literal
  unary := unary
  binary := binary lib
  invoke := lib
  collect := Empty.elim
  elements := Empty.elim
  select := select

/-- An optional id is already represented by its exact payload type. -/
def unwrap {a b : Kind} : Optional a b → Value a → Option (Value b)
  | .path, result => result

/-- Bind only immutable queries. Failure propagates to the caller. -/
abbrev runtime (lib : Calls) : Runtime actions where
  toMeaning := meaning lib
  payload := unwrap
  items := Empty.elim
  act := Empty.elim

end Blood.Compiler.Own.Flow.Program
