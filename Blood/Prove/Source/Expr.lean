import Blood.Prove.Source.Context

namespace Blood.Prove.Source
open Witness

/-- The two internal callees. Both are linked to their source bodies
before the final execution theorem. An outer none denotes a stuck call. -/
structure Calls where
  /-- The signed arithmetic helper. -/
  add : Int64 → Int64 → Option (Option Int64)
  /-- The scoped entry point. -/
  replayPath : List Edge → Nat → Nat → UInt32 → UInt32 → Int64 → List UInt32 → Option Verdict

/-- Binary operations of the replay kernel, indexed by the common operand
type. Each produces a Boolean. -/
inductive Test : Ty → Type where
  /-- Boolean equivalence. -/
  | same : Test .bool
  /-- Boolean inequivalence. -/
  | differs : Test .bool
  /-- Distinct vertices. -/
  | different : Test .u32
  /-- Equal lengths. -/
  | equal : Test .u64
  /-- Strict comparison of lengths. -/
  | above : Test .u64
  /-- Inclusive comparison of lengths. -/
  | atLeast : Test .u64
  /-- Signed strict comparison. -/
  | greater : Test .i64
  /-- Signed inclusive comparison. -/
  | ge : Test .i64

/-- Strict comparison semantics. -/
def Test.eval {t : Ty} : Test t → t.Val → t.Val → Bool
  | .same, a, b => a == b
  | .differs, a, b => a != b
  | .different, a, b => a != b
  | .equal, a, b => a == b
  | .above, a, b => decide (a > b)
  | .atLeast, a, b => decide (a ≥ b)
  | .greater, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

/-- Source expressions. Indexed constructors fix the input and output
types of all primitives, record fields, variants, and calls. -/
inductive Expr : Context → Ty → Type where
  /-- A typed local. -/
  | read {Γ n t} (ref : Ref n t Γ) : Expr Γ t
  /-- The length zero. -/
  | zero {Γ} : Expr Γ .u64
  /-- Signed zero. -/
  | nilCost {Γ} : Expr Γ .i64
  /-- Signed minus one. -/
  | minusOne {Γ} : Expr Γ .i64
  /-- The u64 ceiling. -/
  | max {Γ} : Expr Γ .u64
  /-- Exact widening. -/
  | widen {Γ} (x : Expr Γ .u32) : Expr Γ .u64
  /-- Constraint vector length. -/
  | count {Γ} (xs : Expr Γ .edges) : Expr Γ .u64
  /-- Ordinal vector length. -/
  | length {Γ} (xs : Expr Γ .indices) : Expr Γ .u64
  /-- Bounds-checked constraint lookup. -/
  | edge {Γ} (xs : Expr Γ .edges) (i : Expr Γ .u64) : Expr Γ .edge
  /-- Bounds-checked ordinal lookup. -/
  | index {Γ} (xs : Expr Γ .indices) (i : Expr Γ .u64) : Expr Γ .u32
  /-- First endpoint. -/
  | left {Γ} (e : Expr Γ .edge) : Expr Γ .u32
  /-- Second endpoint. -/
  | right {Γ} (e : Expr Γ .edge) : Expr Γ .u32
  /-- Signed edge cost. -/
  | cost {Γ} (e : Expr Γ .edge) : Expr Γ .i64
  /-- Machine addition with wrapping semantics. -/
  | wrap {Γ} (x y : Expr Γ .i64) : Expr Γ .i64
  /-- Absent signed result. -/
  | absent {Γ} : Expr Γ .checked
  /-- Present signed result. -/
  | present {Γ} (s : Expr Γ .i64) : Expr Γ .checked
  /-- Compare two arguments of a common type. -/
  | test {Γ t} (op : Test t) (x y : Expr Γ t) : Expr Γ .bool
  /-- Short-circuit conjunction. -/
  | both {Γ} (x y : Expr Γ .bool) : Expr Γ .bool
  /-- Short-circuit disjunction. -/
  | either {Γ} (x y : Expr Γ .bool) : Expr Γ .bool
  /-- Explicit grouping. -/
  | group {Γ t} (e : Expr Γ t) : Expr Γ t
  /-- Construct the success variant. -/
  | valid {Γ} (s : Expr Γ .i64) (k : Expr Γ .u64) : Expr Γ .verdict
  /-- Construct the failure variant. -/
  | reject {Γ} (err : Error) (i : Expr Γ .u64) : Expr Γ .verdict
  /-- Test a variant. -/
  | success {Γ} (v : Expr Γ .verdict) : Expr Γ .bool
  /-- Invoke the arithmetic function by its declaration. -/
  | add {Γ} (x y : Expr Γ .i64) : Expr Γ .checked
  /-- Invoke the scoped checker by its declaration. -/
  | scoped {Γ} (edges : Expr Γ .edges) (active limit : Expr Γ .u64)
      (src dst : Expr Γ .u32) (bound : Expr Γ .i64) (indices : Expr Γ .indices) :
      Expr Γ .verdict

/-- Lookup is resolved when constructing the syntax tree. -/
abbrev var (n : String) {Γ : Context} {t : Ty}
    (found : (resolve n t Γ).isSome = true := by decide) : Expr Γ t :=
  .read ((resolve n t Γ).get found)

/-- Unsuccessful indexing or calling is observable as none, distinct from
a legitimate source-level Option.None or rejected witness. -/
def Expr.eval {Γ : Context} {t : Ty} (calls : Calls) (env : Env Γ) :
    Expr Γ t → Option t.Val
  | .read ref => some (ref.get env)
  | .zero => some 0
  | .nilCost => some 0
  | .minusOne => some (-1)
  | .max => some (2^64 - 1)
  | .widen x => (x.eval calls env).map UInt32.toNat
  | .count xs => (xs.eval calls env).map List.length
  | .length xs => (xs.eval calls env).map List.length
  | .edge xs i => do
    let arr ← xs.eval calls env
    arr[← i.eval calls env]?
  | .index xs i => do
    let arr ← xs.eval calls env
    arr[← i.eval calls env]?
  | .left e => (e.eval calls env).map Edge.a
  | .right e => (e.eval calls env).map Edge.b
  | .cost e => (e.eval calls env).map Edge.c
  | .wrap x y => do return (← x.eval calls env) + (← y.eval calls env)
  | .absent => some none
  | .present s => (s.eval calls env).map some
  | .test op x y => do return op.eval (← x.eval calls env) (← y.eval calls env)
  | .both x y => do if ← x.eval calls env then y.eval calls env else return false
  | .either x y => do if ← x.eval calls env then return true else y.eval calls env
  | .group e => e.eval calls env
  | .valid s k => do return .valid (← s.eval calls env) (← k.eval calls env)
  | .reject err i => do return .reject err (← i.eval calls env)
  | .success v => do
    match ← v.eval calls env with
    | .valid .. => return true
    | .reject .. => return false
  | .add x y => do calls.add (← x.eval calls env) (← y.eval calls env)
  | .scoped edges active limit src dst bound indices => do
    calls.replayPath (← edges.eval calls env) (← active.eval calls env) (← limit.eval calls env)
      (← src.eval calls env) (← dst.eval calls env) (← bound.eval calls env) (← indices.eval calls env)

end Blood.Prove.Source
