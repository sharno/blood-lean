import Blood.Compiler.Signature.Sources.Program.Types

namespace Blood.Compiler.Signature.Sources.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Overlap (Key)
open Surface (Expr)

/-- Qualified type or constructor. -/
def ctor (name : String) : Expr := .field (.field (.var "blood") "OriginSource") name

private def sourceFields (name : String) (id steps : Expr) : Surface.Fields :=
  .cons name id (.cons "steps" steps .nil)

/-- Exact spelling of all supported declarations, values and patterns. -/
abbrev language : Language where
  Kind := Kind
  spell := spell
  truth := .bool
  size := .size
  Const := Literal
  Unary := Unary
  Binary := Binary
  Call := Call
  name := fun .starts => "sg_steps_prefix"
  Pattern := Pattern
  constant := fun
    | .zero => .number "0"
    | .copied => ctor "CopiedReadOnly"
    | .paths | .services | .origins => .vector .nil
  unary := fun
    | .count _, x => .call (.field x "len") .nil
    | .input, x => .field x "input"
    | .steps, x => .field x "steps"
    | .cloneSteps, x | .clone, x => .call (.field x "clone") .nil
    | .reserve, n => .call (.field (.var "Vec") "with_capacity") (.cons n .nil)
    | .service, x => .record (ctor "ScopedService") (.cons "slot" x .nil)
    | .single, x => .vector (.cons x .nil)
  binary := fun
    | .eq, x, y | .same, x, y | .equals, x, y => .binary .eq x y
    | .contains, xs, x => .call (.field xs "contains") (.cons x .nil)
    | .add, x, y => .binary .add x y
    | .path, x, y => .record (.field (.var "blood") "ParamPath") (sourceFields "input" x y)
    | .make tag, x, y => .record (ctor tag.name) (sourceFields tag.field x y)
  pattern := fun
    | .path tag => .record (ctor tag.name)
        (sourceFields tag.field (.var tag.field) (.var "steps"))
    | .service => .record (ctor "ScopedService") (.cons "slot" (.var "slot") .nil)
    | .isHeld => ctor "Held"
    | .copied => ctor "CopiedReadOnly"
    | .any => .var "_"

/-- An immutable operand. -/
abbrev Term := Prove.Source.Typed.Term language

/-- Values under all names in scope. -/
abbrev Env := Environment Value

/-- Resolved local reads. -/
def read {Γ : Scope} {k : Kind} (name : String)
    (ok : (resolve name k Γ).isSome = true := by rfl) : Term Γ k :=
  .var ((resolve name k Γ).get ok)

/-- The collection seen at loop entry. -/
def items : {a b : Kind} → Element a b → Value a → List (Value b)
  | _, _, .path, xs => xs
  | _, _, .origin, xs => xs
  | _, _, .service, xs => xs

/-- The constructors are disjoint. Only a matching pattern supplies
local bindings, in the order declared in fields. -/
def select : {k : Kind} → {Δ : Scope} → Pattern k Δ → Value k → Option (Env Δ)
  | _, _, .path .storage, .storage p | _, _, .path .held, .held p
  | _, _, .path .slot, .typeSlot p | _, _, .path .capture, .callableEnv p =>
    some (p.input, p.steps, ())
  | _, _, .service, .scopedService s => some (s, ())
  | _, _, .copied, .copiedReadOnly | _, _, .isHeld, .held _ | _, _, .any, _ => some ()
  | _, _, .copied, _ | _, _, .path _, _ | _, _, .service, _ | _, _, .isHeld, _ => none

/-- Reuse the certified comparison library for the immutable dependency. -/
def invoke (lib : Code.Calls) : {Γ : Scope} → {k : Kind} → Call Γ k → Env Γ → Option (Value k)
  | _, _, .starts, (xs, ys, ()) => lib .starts (xs, ys, ())

/-- Read-only semantics. Copies preserve value and tags, and capacity
arithmetic fails if an intermediate u64 sum would overflow. -/
abbrev meaning (lib : Code.Calls) : Meaning language where
  Value := Value
  test := id
  boolean := id
  index := id
  bound := id
  constant := fun
    | .zero => 0
    | .copied => .copiedReadOnly
    | .paths => []
    | .services => []
    | .origins => []
  unary := fun
    | .count e, xs => some (items e xs).length
    | .input, p => some p.input
    | .steps, p => some p.steps
    | .cloneSteps, xs => some xs
    | .clone, x => some x
    | .reserve, _ => some []
    | .service, s => some (.scopedService s)
    | .single, x => some [x]
  binary := fun
    | .eq, a, b | .same, a, b => some (decide (a = b))
    | .equals, a, b => some (decide (a = b))
    | .contains, xs, x => some (decide (x ∈ xs))
    | .add, a, b => if a + b < 2^64 then some (a+b) else none
    | .path, x, ys => some ⟨x, ys⟩
    | .make tag, x, ys => some (tag.make ⟨x, ys⟩)
  invoke := invoke lib
  collect := Empty.elim
  elements := Empty.elim
  select := select

end Blood.Compiler.Signature.Sources.Program
