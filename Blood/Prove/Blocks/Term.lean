import Blood.Prove.Blocks.Data

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

/-- Comparisons on lengths, indices and block identifiers. -/
inductive Test where
  /-- Equality. -/
  | eq
  /-- Upper bound. -/
  | le
  /-- Strict lower bound. -/
  | gt
  /-- Inclusive lower bound. -/
  | ge
deriving Repr, DecidableEq

/-- Source operator. -/
def Test.op : Test → Surface.Op
  | .eq => .eq
  | .le => .le
  | .gt => .gt
  | .ge => .ge

/-- Mathematical comparison on already evaluated values. -/
def Test.eval : Test → Nat → Nat → Bool
  | .eq, x, y => decide (x = y)
  | .le, x, y => decide (x ≤ y)
  | .gt, x, y => decide (x > y)
  | .ge, x, y => decide (x ≥ y)

/-- Two local vectors inside the mutable scratch parameter. -/
inductive Field where
  /-- Pending entries. -/
  | stack
  /-- Output entries. -/
  | nodes
deriving Repr, DecidableEq

/-- Name of the field in a source term. -/
def Field.name : Field → String
  | .stack => "dom_stack"
  | .nodes => "dom_nodes"

/-- Read a field without changing either vector. -/
def Field.read : Field → Scratch → List Nat
  | .stack, sc => sc.stack
  | .nodes, sc => sc.nodes

/-- Replace one vector and keep the others. -/
def Field.write : Field → Scratch → List Nat → Scratch
  | .stack, sc, xs => { sc with stack := xs }
  | .nodes, sc, xs => { sc with nodes := xs }

/-- Expressions, with a local context and one result type. -/
inductive Term : Context → Ty → Type where
  /-- Typed variable. -/
  | var {Γ n t} (ref : Ref n t Γ) : Term Γ t
  /-- A source literal in the u64 range. -/
  | num {Γ} (n : Fin (2^64)) : Term Γ .size
  /-- The orderedness predicate for integer sort keys never rejects a key. -/
  | no {Γ} : Term Γ .bool
  /-- Compare positions. -/
  | test {Γ} (op : Test) (a b : Term Γ .size) : Term Γ .bool
  /-- Compare ranks. -/
  | le {Γ} (a b : Term Γ .word) : Term Γ .bool
  /-- Compare marks. -/
  | ne {Γ} (a b : Term Γ .word) : Term Γ .bool
  /-- Three-way rank comparison. -/
  | cmp {Γ} (a b : Term Γ .word) : Term Γ .ordering
  /-- Short-circuit conjunction. -/
  | both {Γ} (a b : Term Γ .bool) : Term Γ .bool
  /-- Boolean negation. -/
  | negate {Γ} (a : Term Γ .bool) : Term Γ .bool
  /-- The right test can see the payload only on a match. -/
  | whenSome {Γ} (name : String) (a : Term Γ .stop)
      (check : Term ((name, .size) :: Γ) .bool) : Term Γ .bool
  /-- Checked addition on u64. -/
  | add {Γ} (a b : Term Γ .size) : Term Γ .size
  /-- Checked subtraction on u64. -/
  | sub {Γ} (a b : Term Γ .size) : Term Γ .size
  /-- Exact conversion of u32 to u64. -/
  | widen {Γ} (a : Term Γ .word) : Term Γ .size
  /-- Lookup with an explicit failure for invalid indexing. -/
  | get {Γ} (buf : Term Γ .buffer) (i : Term Γ .size) : Term Γ .word
  /-- Vector lookup. -/
  | index {Γ} (xs : Term Γ .ids) (i : Term Γ .size) : Term Γ .size
  /-- Vector length. -/
  | len {Γ} (xs : Term Γ .ids) : Term Γ .size
  /-- Clone a vector. -/
  | copy {Γ} (xs : Term Γ .ids) : Term Γ .ids
  /-- Two-element vector display. -/
  | pair {Γ} (a b : Term Γ .size) : Term Γ .ids
  /-- Construct a sort key. -/
  | record {Γ} (rank : Term Γ .word) (block : Term Γ .size) : Term Γ .entry
  /-- Read a rank inside the trait implementation. -/
  | rank {Γ} (item : Term Γ .self) : Term Γ .word
  /-- Read a block id from a decorated item. -/
  | block {Γ} (item : Term Γ .entry) : Term Γ .size
  /-- Comprehension over the input ids. -/
  | decorate {Γ} (n : String) (xs : Term Γ .ids)
      (item : Term ((n, .size) :: Γ) .entry) : Term Γ .rows
  /-- Comprehension over the sorted keys. -/
  | unpack {Γ} (n : String) (xs : Term Γ .rows)
      (item : Term ((n, .entry) :: Γ) .size) : Term Γ .ids
  /-- Conditional expression. -/
  | choose {Γ t} (cond : Term Γ .bool) (yes no : Term Γ t) : Term Γ t
  /-- Read a vector in the current scratch state. -/
  | list {Γ} (sc : Term Γ .scratch) (field : Field) : Term Γ .ids
  /-- Read a stamp, preserving the same bounds check as an ordinary buffer. -/
  | mark {Γ} (sc : Term Γ .scratch) (idx : Term Γ .size) : Term Γ .word

/-- Resolve a name in the current typed scope. -/
def read {Γ : Context} {t : Ty} (name : String)
    (found : (resolve name t Γ).isSome = true := by decide) : Term Γ t :=
  .var (localRef name found)

/-- Bounds checks return none. Both vector comprehensions evaluate their
bodies at the new local binding, and may stop on the first failure. -/
def Term.eval {Γ : Context} {t : Ty} (env : Env Γ) : Term Γ t → Option t.Value
  | .var r => some (r.get env)
  | .num n => some n.val
  | .no => some false
  | .test op a b => do return op.eval (← a.eval env) (← b.eval env)
  | .le a b => do return decide ((← a.eval env) ≤ (← b.eval env))
  | .ne a b => do return decide ((← a.eval env) ≠ (← b.eval env))
  | .cmp a b => do return compare (← a.eval env) (← b.eval env)
  | .both a b => do if ← a.eval env then b.eval env else return false
  | .negate a => do return !(← a.eval env)
  | .whenSome _ a check => do
    let some v ← a.eval env | return false
    check.eval (v, env)
  | .add a b => do
    let s := (← a.eval env) + (← b.eval env)
    guard (s < 2^64)
    return s
  | .sub a b => do
    let x ← a.eval env
    let y ← b.eval env
    guard (y ≤ x)
    return x - y
  | .widen x => do return (← x.eval env).toNat
  | .get xs i => do (← xs.eval env)[← i.eval env]?
  | .index xs i => do (← xs.eval env)[← i.eval env]?
  | .len xs => do return (← xs.eval env).length
  | .copy xs => xs.eval env
  | .pair x y => do return [← x.eval env, ← y.eval env]
  | .record r b => do return ⟨← r.eval env, ← b.eval env⟩
  | .rank e => do return (← e.eval env).rank
  | .block e => do return (← e.eval env).block
  | .decorate _ xs body => do (← xs.eval env).mapM fun x => body.eval (x, env)
  | .unpack _ xs body => do (← xs.eval env).mapM fun x => body.eval (x, env)
  | .choose c a b => do if ← c.eval env then a.eval env else b.eval env
  | .list sc field => do return field.read (← sc.eval env)
  | .mark sc i => do (← sc.eval env).stamps.cells[← i.eval env]?

end Blood.Prove.Blocks
