import Blood.Compiler.Types.Program.Language

namespace Blood.Compiler.Types.Program
open Prove.Source (Environment)
open Prove.Source.Typed (Meaning)

/-- Only the five helper functions depend on the source library. All
constructors are interpreted below by their fields. -/
structure Imports where
  /-- The out-of-range ID. -/
  absent : Option Nat
  /-- Compare two binder vectors. -/
  binders : List (Binder × Nat) → List (Binder × Nat) → Option Bool
  /-- Recognize child-free heads in the direct comparison domain. -/
  leaf : Ty → Option Bool
  /-- Read one child, with optional absence distinct from failed evaluation. -/
  child : Ty → Nat → Option (Option Nat)
  /-- Enumerate a node's children. -/
  children : Ty → Option (List Nat)

/-- No unresolved call may return a successful value. -/
def empty : Imports := ⟨none, fun _ _ => none, fun _ => none, fun _ _ => none, fun _ => none⟩

/-- Interpret constructors from named fields and call the chosen library. -/
def invoke (lib : Imports) {Γ k} : Call Γ k → Environment Value Γ → Option (Value k)
  | .absent, _ => lib.absent
  | .binders, (ps, qs, _) => lib.binders ps qs
  | .leaf, (v, _) => lib.leaf v
  | .child, (v, i, _) => lib.child v i
  | .children, (v, _) => lib.children v
  | .kid, (x, y, rule, _) => some (.kid x y rule)
  | .kids, (n, _) => some (.kids n)
  | .nominal, (n, _) => some (.nominal n)
  | .formal, (mode, ty, _) => some (mode, ty)
  | .named, (slot, args, _) => some (.named slot.slots slot.forwarded args)
  | .tuple, (xs, _) => some (.tuple xs)
  | .array, (n, child, _) => some (.array n child)
  | .slice, (child, _) => some (.slice child)
  | .buf, (child, _) => some (.buf child)
  | .view, (child, _) => some (.view child)
  | .mut, (child, _) => some (.mut child)
  | .simd, (child, n, _) => some (.simd child n)
  | .fn, (ps, r, _) => some (.fn ps r)
  | .closure, (ps, r, f, _) => some (.closure ps r f)

/-- No type-table access is implicit in a literal. -/
def literal {k} : Const k → Value k
  | .bool b => b
  | .zero => 0
  | .one => 1
  | .max => 2^32 - 1
  | .missing => none
  | .empty => []
  | .convention c => c
  | .rel r => r
  | .rule _ r => r
  | .differ => .differ
  | .same => .same

/-- IDs and scalar payloads use their mathematical values. -/
def unary {a b} : Unary a b → Value a → Option (Value b)
  | .nodes, t => some t
  | .wide, v => some v
  | .ofSize, v => if v < 2^32 then some v else none
  | .index, k => some k
  | .neg, x => some (!x)
  | .nodeCount, xs => some xs.length
  | .paramCount, ps => some ps.length
  | .count, xs => some xs.length
  | .mode, p => some p.1
  | .ty, p => some p.2
  | .present, v => some (some v)
  | .clone _, v => some v

/-- Out-of-range vector operations fail the whole expression. -/
def binary {a b c} : Binary a b c → Value a → Value b → Option (Value c)
  | .eqSize, x, y => some (decide (x = y))
  | .neq, x, y => some (decide (x ≠ y))
  | .lt, x, y => some (decide (x < y))
  | .ge, x, y => some (decide (x ≥ y))
  | .plus, x, y => some (x + y)
  | .narrower, x, y => some (decide (x < y))
  | .noWider, x, y => some (decide (x ≤ y))
  | .eqWord, x, y => some (decide (x = y))
  | .eqFlag, x, y => some (decide (x = y))
  | .eqNode, x, y => some (decide (x = y))
  | .eqBinder, x, y => some (decide (x = y))
  | .pair, x, y => some (x, y)
  | .nodeAt, xs, i => xs[i]?
  | .atId, xs, i => xs[i]?
  | .paramAt, xs, i => xs[i]?

/-- Pair patterns require both sides. No failed arm contributes bindings. -/
def select {k Δ} : Pattern k Δ → Value k → Option (Environment Value Δ)
  | .node p, x => p.select x
  | .pair p q, (x, y) => do
    let l ← p.select x
    let r ← q.select y
    return Prove.Source.Typed.prepend l r
  | .any, _ => some ()
  | .rule r, v => if r = v then some () else none
  | .rel r, v => if r = v then some () else none
  | .binder _ b, v => if b = v then some () else none
  | .writable, .mut | .writable, .move => some ()
  | .writable, .view => none
  | .present, x => x.map (·, ())

/-- Evaluation is independent of the spelling of a successful parse. -/
abbrev meaning (lib : Imports) : Meaning language where
  Value := Value
  test := id
  boolean := id
  index := id
  bound := id
  constant := literal
  unary := unary
  binary := binary
  invoke := invoke lib
  select := select
  collect := fun | .params, ps => ps
  elements := fun | .params, ps => ps

end Blood.Compiler.Types.Program
