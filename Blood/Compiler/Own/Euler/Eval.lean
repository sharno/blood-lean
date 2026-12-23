import Blood.Compiler.Own.Euler.Types

namespace Blood.Compiler.Own.Euler
open Prove.Source (Ref resolve Environment)
open Prove.Source.Typed (Language Meaning Mutable Effects Flow Result Cmd)
open Surface (Expr)

/-- Update a timestamp only when the path row exists. -/
def write (f : Stamp → Stamp) (t : Tree) (i : Nat) : Option Tree := do
  let _ ← t.cells[i]?
  return { t with marks := fun k => if k = ⟨i⟩ then f (t.marks k) else t.marks k }

/-- Preserve the two independent index spaces. A bad stack subscript
or path subscript cannot succeed. -/
def update {a b : Kind} : Target a b → Value a → Nat → Value b → Option (Value a)
  | .cursor, xs, i, v => if i < xs.length then some (xs.set i v) else none
  | .enter, t, i, v => write (fun x => { x with enter := v }) t i
  | .leave, t, i, v => write (fun x => { x with leave := v }) t i

/-- Evaluate expressions before effects. There is no path traversal
primitive. Every arithmetic operation can fail on overflow. -/
abbrev semantics : Mutable effects where
  Value := Value
  invoke := Empty.elim
  test := id
  boolean := id
  index := id
  bound := id
  constant := fun
    | .empty => []
    | .zero => 0
    | .one | .initial => 1
  unary := fun
    | .ordinal, x => some x.index
    | .roots, t => some t.roots
    | .children, t => some (t.cells.map Cell.children)
    | .len, xs => some xs.length
  binary := fun
    | .get, xs, i => xs[i]?
    | .gt, x, y => some (decide (x > y))
    | .lt, x, y => some (decide (x < y))
    | .sub, x, y => if y ≤ x then some (x - y) else none
    | .add, x, y => if x + y < 2^64 then some (x + y) else none
    | .tick, x, y => if x + y < 2^32 then some (x + y) else none
  collect := Empty.elim
  elements := Empty.elim
  select := Empty.elim
  items := id
  vector := id
  update := update

/-- A variable reference resolved by name and type before evaluation. -/
def dest {Γ : language.Scope} {k : Kind} (name : String)
    (ok : (resolve name k Γ).isSome = true := by decide) : Ref name k Γ :=
  (resolve name k Γ).get ok

/-- Expressions in the traversal language. -/
abbrev Term := Prove.Source.Typed.Term language

/-- Read an existing binding. -/
def read {Γ : language.Scope} {k : Kind} (name : String)
    (ok : (resolve name k Γ).isSome = true := by decide) : Term Γ k :=
  .var (dest name ok)

/-- Statements under the traversal vocabulary. -/
abbrev Command := Prove.Source.Typed.Cmd effects

end Blood.Compiler.Own.Euler
