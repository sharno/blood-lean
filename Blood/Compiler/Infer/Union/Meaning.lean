import Blood.Compiler.Infer.Union.Syntax

namespace Blood.Compiler.Infer.Rule
open Prove.Source (Environment)
open Prove.Source.Typed (Meaning)

/-- Any imported implementation must distinguish absent results from failed calls. -/
abbrev Join := Constraint → Constraint → Option (Option Constraint)

/-- Read inference vectors in the order exposed to Blood. -/
def unary {a b : Kind} : Unary a b → Value a → Option (Value b)
  | .index, v => some v.index
  | .ofIndex, i => some ⟨i⟩
  | .slots, a => some a.table.rows.slots
  | .ranks, a => some a.table.rows.ranks
  | .tys, a => some a.tys
  | .marks, a => some a.table.marks.reverse
  | .len, xs => some xs.length
  | .present, x => some (some x)
  | .link, p => some (.link p)

/-- Reads fail on missing data. Comparisons preserve the original widths. -/
def binary {a b c : Kind} : Binary a b c → Value a → Value b → Option (Value c)
  | .get, xs, i => xs[i]?
  | .lower, x, y => some (decide (x < y))
  | .tie, x, y => some (decide (x = y))
  | .same, x, y => some (decide (x = y))
  | .equal, x, y => some (decide (x = y))
  | .ne, x, y => some (decide (x ≠ y))
  | .lt, x, y => some (decide (x < y))
  | .ge, x, y => some (decide (x ≥ y))
  | .pair, x, y => some (x, y)

/-- The only imported query is a call to the independently checked
literal join. Named fields follow the signatures in Call. -/
def invoke (join : Join) {Γ : Scope} {k : Kind} :
    Call Γ k → Environment Value Γ → Option (Value k)
  | .join, (p, c, ()) => join p c
  | .int, (h, l, ()) => some (.intLit h l)
  | .float, (b, ()) => some (.floatLit b)
  | .undo, (i, s, r, ()) => some ⟨i, ⟨s, r⟩⟩
  | .unbound, (s, o, k, ()) => some (.unbound ⟨s, o⟩ k)
  | .mismatch, (l, r, ()) => some (.mismatch l r)

/-- A successful pattern match supplies exactly the requested bindings.
In particular, a pair of general variables matches the first two arms. -/
def select {k : Kind} {Γ : Scope} : Pattern k Γ → Value k → Option (Environment Value Γ)
  | .left, (.general, c) => some (c, ())
  | .left, (.intLit .., _) | .left, (.floatLit _, _) => none
  | .right, (p, .general) => some (p, ())
  | .right, (_, .intLit ..) | .right, (_, .floatLit _) => none
  | .ints, (.intLit h l, .intLit ..) => some (h, l, ())
  | .ints, (.general, _) | .ints, (.floatLit _, _) | .ints, (.intLit .., .general)
  | .ints, (.intLit .., .floatLit _) => none
  | .floats, (.floatLit b, .floatLit _) => some (b, ())
  | .floats, (.general, _) | .floats, (.intLit .., _) | .floats, (.floatLit _, .general)
  | .floats, (.floatLit _, .intLit ..) => none
  | .mixed, (.intLit .., .floatLit _) | .mixed, (.floatLit _, .intLit ..) => some ()
  | .mixed, (.general, _) | .mixed, (.intLit .., .general) | .mixed, (.floatLit _, .general)
  | .mixed, (.intLit .., .intLit ..) | .mixed, (.floatLit _, .floatLit _) => none
  | .parent, .unbound o k => some (o.site, o.reason, k, ())
  | .parent, .link _ | .parent, .bound _ => none
  | .child, .unbound _ k => some (k, ())
  | .child, .link _ | .child, .bound _ => none
  | .other, .link _ | .other, .bound _ => some ()
  | .other, .unbound .. => none
  | .hasSlot, some _ => some ()
  | .hasSlot, none => none
  | .slot, some s => some (s, ())
  | .slot, none => none

/-- The pure expression evaluator, parameterized by its linked dependency. -/
abbrev meaning (join : Join) : Meaning language where
  Value := Value
  test := id
  boolean := id
  bound := id
  index := id
  constant := fun
    | .zero => 0
    | .one => 1
    | .absent => none
  unary := unary
  binary := binary
  invoke := invoke join
  select := select
  elements := Empty.elim
  collect := Empty.elim

end Blood.Compiler.Infer.Rule
