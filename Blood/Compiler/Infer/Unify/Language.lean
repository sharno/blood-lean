import Blood.Compiler.Infer.Unify.Solve
import Blood.Compiler.Types.Program.Patterns
import Blood.Prove.Source.Typed.Control.Fallible

namespace Blood.Compiler.Infer.Unify.Source
open Prove.Source (Environment Ref)
open Prove.Source.Typed (Language Meaning)
open Occurs (State)

/-- Types visible to the unifier. The result of a fallible call is
separate from its error payload and from ordinary unit. -/
inductive Kind where
  /-- A conditional. -/
  | bool
  /-- A vector offset. -/
  | size
  /-- A signature row, dimension, or variant ordinal. -/
  | word
  /-- Nominal reference relative to the body. -/
  | path
  /-- The result of looking up a signature. -/
  | row
  /-- Both lookups evaluated before the match. -/
  | rows
  /-- A unification variable. -/
  | var
  /-- A body type. -/
  | ty
  /-- The node at an interned type ID. -/
  | node
  /-- Ordered cache key. -/
  | pair
  /-- Ordered vector of type IDs. -/
  | ids
  /-- Ordered signature parameters. -/
  | params
  /-- An individual signature parameter. -/
  | param
  /-- One parameter's passing convention. -/
  | binder
  /-- The body type table. -/
  | types
  /-- Names interpreted by row_at. -/
  | sigs
  /-- Read, write or exact. -/
  | rel
  /-- Mutable inference state. -/
  | state
  /-- Mutable comparison cache. -/
  | memo
  /-- Saved undo offset. -/
  | mark
  /-- Unification diagnostic. -/
  | error
  /-- The effect of a unit-returning procedure that may fail. -/
  | outcome
deriving DecidableEq

/-- Names and types in their lexical order. -/
abbrev Scope := List (String × Kind)

/-- Parameter and local annotation spelling. -/
def spell : Kind → Surface.Ty
  | .bool => .named "bool"
  | .size => .named "u64"
  | .word => .named "u32"
  | .path => .named "blood.SlotPath"
  | .row => .app "Option" (.named "u32")
  | .rows => .pair (.app "Option" (.named "u32")) (.app "Option" (.named "u32"))
  | .var => .named "blood.UVarId"
  | .ty => .named "blood.TyId"
  | .node => .named "blood.TyNode"
  | .pair => .named "TyPair"
  | .ids => .app "Vec" (.named "blood.TyId")
  | .params => .app "Vec" (.named "blood.SigParam")
  | .param => .named "blood.SigParam"
  | .binder => .named "blood.Binder"
  | .types => .named "blood.Types"
  | .sigs => .named "blood.Sigs"
  | .rel => .named "Rel"
  | .state => .named "InferTable"
  | .memo => .named "InferPairs"
  | .mark => .named "InferMark"
  | .error => .named "UnifyErr"
  | .outcome => .unit

/-- Runtime representation of each source type. -/
abbrev Value : Kind → Type
  | .bool => Bool
  | .size => Nat
  | .word => Nat
  | .path => Types.Path
  | .row => Option Nat
  | .rows => Option Nat × Option Nat
  | .var => Var
  | .ty => TypeId
  | .node => Ty
  | .pair => Pair
  | .ids => List Nat
  | .params => List (Binder × Nat)
  | .param => Binder × Nat
  | .binder => Binder
  | .types => List Ty
  | .sigs => Signatures
  | .rel => Types.Rel
  | .state => State
  | .memo => Memo
  | .mark => Mark
  | .error => UnifyErr
  | .outcome => Except UnifyErr Unit

/-- The two diagnostics with a common pair of type fields. -/
inductive Difference where
  /-- Ordinary mismatch. -/
  | type
  /-- Viewness mismatch. -/
  | view

/-- Tag used by both the constructor and the destructuring pattern. -/
def Difference.name : Difference → String
  | .type => "Mismatch"
  | .view => "ViewMismatch"

/-- Constants in the comparison routines. -/
inductive Literal : Kind → Type where
  /-- Start of a full-vector traversal. -/
  | zero : Literal .size
  /-- An explicitly typed zero in a u64 comparison. -/
  | zero64 : Literal .size
  /-- An explicitly typed one in a u64 decrement. -/
  | one64 : Literal .size
  /-- A Boolean result. -/
  | bool (v : Bool) : Literal .bool
  /-- Parameter types and most children require exact equality. -/
  | exactRel : Literal .rel
  /-- Diagnostic comparisons use read mode. -/
  | readRel : Literal .rel

/-- Pure observations of inputs and parameter fields. -/
inductive Unary : Kind → Kind → Type where
  /-- Negate a test. -/
  | neg : Unary .bool .bool
  /-- Ordinal to physical offset. -/
  | index : Unary .ty .size
  /-- Bound for body node lookups. -/
  | count : Unary .types .size
  /-- Current inline comparison allowance. -/
  | remaining : Unary .memo .size
  /-- Number of type IDs. -/
  | idCount : Unary .ids .size
  /-- Number of parameters. -/
  | paramCount : Unary .params .size
  /-- Parameter type. -/
  | paramType : Unary .param .ty
  /-- Parameter convention. -/
  | mode : Unary .param .binder
  /-- Forwarding distinguishes otherwise equal paths. -/
  | forwarded : Unary .path .bool
  /-- Number of slots in a path. -/
  | depth : Unary .path .size

/-- Pure operations with two operands. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Interned type equality. -/
  | same : Binary .ty .ty .bool
  /-- Compare the viewness bits. -/
  | different : Binary .bool .bool .bool
  /-- Physical bound check. -/
  | ge : Binary .size .size .bool
  /-- Indexing can fail. -/
  | atNode : Binary .types .size .node
  /-- Exact membership in the completed set. -/
  | known : Binary .memo .pair .bool
  /-- A fallible type-vector access. -/
  | idAt : Binary .ids .size .ty
  /-- A fallible parameter-vector access. -/
  | paramAt : Binary .params .size .param
  /-- Number of items agrees. -/
  | sizeEq : Binary .size .size .bool
  /-- Distinct lengths. -/
  | sizeNe : Binary .size .size .bool
  /-- Unsigned subtraction, with underflow outside the supported execution. -/
  | sub : Binary .size .size .size
  /-- Equal passing conventions. -/
  | modeEq : Binary .binder .binder .bool
  /-- Equality of two u32 values. -/
  | wordEq : Binary .word .word .bool
  /-- Equality of two forwarding or failure flags. -/
  | boolEq : Binary .bool .bool .bool
  /-- Compare just the slot vectors. -/
  | slotsEq : Binary .path .path .bool
  /-- Consult the signature environment. -/
  | lookup : Binary .sigs .path .row
  /-- Preserve both optional results for the subsequent match. -/
  | rows : Binary .row .row .rows
  /-- The fallback compares the entire constructor and all its payloads. -/
  | nodeEq : Binary .node .node .bool

/-- Diagnose a pair of types or a cycle through a variable. -/
inductive Make : Scope → Kind → Type where
  /-- Initialize both fields of a fresh InferPairs from their defaults. -/
  | fresh : Make [] .memo
  /-- The order of left and right is significant. -/
  | pair : Make [("left", .ty), ("right", .ty)] .pair
  /-- Call the read-view helper. -/
  | strip : Make [("types", .types), ("id", .ty), ("rel", .rel)] .ty
  /-- Compare paths in the same module. -/
  | nominal : Make [("sigs", .sigs), ("p", .path), ("q", .path)] .bool
  /-- Compare binder modes in order, including arity. -/
  | binders : Make [("ps", .params), ("qs", .params)] .bool
  /-- Expected and actual IDs, in that order. -/
  | diff (kind : Difference) : Make [("left", .ty), ("right", .ty)] .error
  /-- The variable and the offending type reside in different tables. -/
  | cycle : Make [("var", .var), ("ty", .ty)] .error

/-- A catch binds exactly the fields of its own tag. -/
inductive Pattern : Kind → Scope → Type where
  /-- Test for the exact policy. -/
  | exactRel : Pattern .rel []
  /-- Test for a read. -/
  | readRel : Pattern .rel []
  /-- Bottom type. -/
  | never : Pattern .node []
  /-- Bind a variable ID using its spelling in this arm. -/
  | variable (key : String) : Pattern .node [(key, .var)]
  /-- Test a view without introducing an element. -/
  | viewTag : Pattern .node []
  /-- The explicitly written final catch-all arm. -/
  | anyNode : Pattern .node []
  /-- A bare inference tag test. -/
  | inferTag : Pattern .node []
  /-- Bind a single element or lane. -/
  | element (how : Types.Program.Element) (key : String) : Pattern .node [(key, .ty)]
  /-- Nominal head and ordered type arguments. -/
  | named (path args : String) : Pattern .node [(path, .path), (args, .ids)]
  /-- Nominal head and variant index. -/
  | variant (path index : String) : Pattern .node [(path, .path), (index, .word)]
  /-- Length and element ID. -/
  | array (len elem : String) : Pattern .node [(len, .word), (elem, .ty)]
  /-- Lane ID and width, in the order used by the constructor. -/
  | simd (lane width : String) : Pattern .node [(lane, .ty), (width, .word)]
  /-- Product components. -/
  | tuple (items : String) : Pattern .node [(items, .ids)]
  /-- Parameter and result types. -/
  | fn (ps ret : String) : Pattern .node [(ps, .params), (ret, .ty)]
  /-- Closures also compare failure propagation. -/
  | closure (ps ret flag : String) : Pattern .node [(ps, .params), (ret, .ty), (flag, .bool)]
  /-- Both comparison diagnostics rename the fields locally. -/
  | diff (kind : Difference) : Pattern .error [("l", .ty), ("r", .ty)]
  /-- The cycle arm uses field shorthand. -/
  | cycle : Pattern .error [("var", .var), ("ty", .ty)]
  /-- The two successful signature lookups. -/
  | present : Pattern .rows [("a", .word), ("b", .word)]
  /-- Wildcard after testing the pair. -/
  | anyRows : Pattern .rows []

/-- A qualified constructor in a pattern or expression. -/
def diagnostic (tag : String) : Surface.Expr := .field (.var "UnifyErr") tag

/-- Fully qualified type node tag. -/
def nodeTag (tag : String) : Surface.Expr := .field (.field (.var "blood") "TyNode") tag

private def someRow (n : String) : Surface.Expr :=
  .call (.field (.var "Option") "Some") (.cons (.var n) .nil)

-- The checker refers to the IR constructors across a module boundary.
-- Preserve its qualification and the written order of the field aliases.
private def fields (tag : Types.Tag) (names : List (String × String)) : Surface.Expr :=
  .record (nodeTag tag.spell) (names.foldr (fun (key, n) acc => .cons key (.var n) acc) .nil)

/-- Primitive spelling and ordered record fields. -/
abbrev language : Language where
  Kind := Kind
  spell := spell
  truth := .bool
  size := .size
  Const := Literal
  Unary := Unary
  Binary := Binary
  Call := Make
  name := fun
    | .fresh => "InferPairs"
    | .pair => "TyPair"
    | .strip => "infer_strip_view"
    | .nominal => "infer_same_nominal"
    | .binders => "infer_binders_same"
    | .diff k => k.name
    | .cycle => "Cycle"
  recordHead := fun
    | .fresh => some (.var "InferPairs")
    | .pair => some (.var "TyPair")
    | .strip | .nominal | .binders => none
    | .diff k => some (diagnostic k.name)
    | .cycle => some (diagnostic "Cycle")
  Pattern := Pattern
  pattern := fun
    | .exactRel => .field (.var "Rel") "Exact"
    | .readRel => .field (.var "Rel") "Read"
    | .never => nodeTag "Never"
    | .variable key => .record (nodeTag "Infer") (.cons "var" (.var key) .nil)
    | .viewTag => nodeTag "View"
    | .anyNode => .var "_"
    | .present => .pair (someRow "a") (someRow "b")
    | .anyRows => .var "_"
    | .inferTag => nodeTag "Infer"
    | .element how key => fields how.source.1 [(how.source.2, key)]
    | .named p xs => fields .named [("slot", p), ("args", xs)]
    | .variant p i => fields .variant [("slot", p), ("variant", i)]
    | .array n x => fields .array [("len", n), ("elem", x)]
    | .simd x n => fields .simd [("lane", x), ("width", n)]
    | .tuple xs => fields .tuple [("items", xs)]
    | .fn ps ret => fields .fn [("params", ps), ("ret", ret)]
    | .closure ps ret f => fields .closure [("params", ps), ("ret", ret), ("forwards_fails", f)]
    | .diff k => .record (diagnostic k.name)
        (.cons "left" (.var "l") (.cons "right" (.var "r") .nil))
    | .cycle => .record (diagnostic "Cycle")
        (.cons "var" (.var "var") (.cons "ty" (.var "ty") .nil))
  constant := fun
    | .zero => .number "0"
    | .zero64 => .number "0u64"
    | .one64 => .number "1u64"
    | .bool v => .var (if v then "true" else "false")
    | .exactRel => .field (.var "Rel") "Exact"
    | .readRel => .field (.var "Rel") "Read"
  unary := fun
    | .neg, x => .unary .not x
    | .index, x => .call (.field (.field (.var "blood") "Ordinal") "index") (.cons x .nil)
    | .count, x => .call (.field (.field x "nodes") "len") .nil
    | .remaining, x => .field x "remaining"
    | .idCount, x | .paramCount, x => .call (.field x "len") .nil
    | .paramType, x => .field x "ty"
    | .mode, x => .field x "binder"
    | .forwarded, x => .field x "forwarded"
    | .depth, x => .call (.field (.field x "slots") "len") .nil
  binary := fun
    | .same, x, y | .sizeEq, x, y | .modeEq, x, y => .binary .eq x y
    | .wordEq, x, y | .boolEq, x, y | .nodeEq, x, y => .binary .eq x y
    | .slotsEq, x, y => .call (.field (.field x "slots") "eq") (.cons (.field y "slots") .nil)
    | .lookup, x, y => .call (.field (.var "blood") "row_at") (.cons x (.cons y .nil))
    | .rows, x, y => .pair x y
    | .different, x, y | .sizeNe, x, y => .binary .ne x y
    | .idAt, x, y | .paramAt, x, y => .index x y
    | .ge, x, y => .binary .ge x y
    | .sub, x, y => .binary .sub x y
    | .atNode, x, y => .index (.field x "nodes") y
    | .known, x, y => .call (.field (.field x "solved") "contains") (.cons y .nil)

/-- Expressions are indexed by both their scope and their result type. -/
abbrev Term := Prove.Source.Typed.Term language

/-- Resolve a name and its expected type before execution. -/
def read {Γ : Scope} {k : Kind} (n : String)
    (ok : (Prove.Source.resolve n k Γ).isSome = true := by rfl) : Term Γ k :=
  .var ((Prove.Source.resolve n k Γ).get ok)

/-- The mutable receiver lives in the caller's scope. -/
def dest {Γ : Scope} (ok : (Prove.Source.resolve "inf" Kind.state Γ).isSome = true := by rfl) :
    Ref "inf" Kind.state Γ := (Prove.Source.resolve "inf" Kind.state Γ).get ok

/-- The cache is a distinct mutable argument. -/
def seen {Γ : Scope} (ok : (Prove.Source.resolve "seen" Kind.memo Γ).isSome = true := by rfl) :
    Ref "seen" Kind.memo Γ := (Prove.Source.resolve "seen" Kind.memo Γ).get ok

/-- Rebuild the diagnostic or start a new cache. -/
def make {Γ : Scope} {k : Kind} : Make Γ k → Environment Value Γ → Option (Value k)
  | .fresh, () => some .fresh
  | .pair, (l, r, ()) => some ⟨l, r⟩
  | .strip, (nodes, t, rel, ()) => some (strip nodes t rel)
  | .nominal, (sigs, p, q, ()) => some (sameNominal sigs p q)
  | .binders, (ps, qs, ()) => some (decide (ps.map Prod.fst = qs.map Prod.fst))
  | .diff .type, (l, r, ()) => some (.mismatch l r)
  | .diff .view, (l, r, ()) => some (.viewMismatch l r)
  | .cycle, (v, t, ()) => some (.cycle v t)

/-- Wrong tags do not introduce any bindings. -/
def select {k : Kind} {Γ : Scope} : Pattern k Γ → Value k → Option (Environment Value Γ)
  | .exactRel, r => if r = .exact then some () else none
  | .readRel, r => if r = .read then some () else none
  | .never, t => if t = .never then some () else none
  | .variable _, t => (variableOf t).map (·, ())
  | .viewTag, t => if (view t).isSome then some () else none
  | .anyNode, _ => some ()
  | .present, (some a, some b) => some (a, b, ())
  | .present, (none, _) | .present, (some _, none) => none
  | .anyRows, _ => some ()
  | .inferTag, t => if (variableOf t).isSome then some () else none
  | .element how _, t => (how.get t).map fun i => (⟨i⟩, ())
  | .named .., t => do
    let .named slots forwarded xs := t | none
    return (⟨slots, forwarded⟩, xs, ())
  | .variant .., t => do
    let .variant slots forwarded i := t | none
    return (⟨slots, forwarded⟩, i, ())
  | .array .., t => do
    let .array n x := t | none
    return (n, ⟨x⟩, ())
  | .simd .., t => do
    let .simd x n := t | none
    return (⟨x⟩, n, ())
  | .tuple _, t => do
    let .tuple xs := t | none
    return (xs, ())
  | .fn .., t => do
    let .fn ps r := t | none
    return (ps, ⟨r⟩, ())
  | .closure .., t => do
    let .closure ps r f := t | none
    return (ps, ⟨r⟩, f, ())
  | .diff .type, .mismatch l r | .diff .view, .viewMismatch l r => some (l, r, ())
  | .cycle, .cycle v t => some (v, t, ())
  | .diff .type, .viewMismatch .. | .diff .view, .mismatch .. | .diff _, .cycle ..
  | .cycle, .mismatch .. | .cycle, .viewMismatch .. => none

/-- Semantics of pure primitives. -/
abbrev meaning : Meaning language where
  Value := Value
  index := id
  test := id
  boolean := id
  bound := id
  constant := fun
    | .zero | .zero64 => 0
    | .one64 => 1
    | .bool v => v
    | .exactRel => .exact
    | .readRel => .read
  unary := fun
    | .neg, b => some (!b)
    | .index, x => some x.index
    | .count, nodes => some nodes.length
    | .remaining, m => some m.remaining
    | .idCount, xs => some xs.length
    | .paramCount, ps => some ps.length
    | .paramType, p => some ⟨p.2⟩
    | .mode, p => some p.1
    | .forwarded, p => some p.forwarded
    | .depth, p => some p.slots.length
  binary := fun
    | .same, x, y => some (decide (x = y))
    | .different, x, y => some (decide (x ≠ y))
    | .ge, x, y => some (decide (x ≥ y))
    | .sub, x, y => if y ≤ x then some (x-y) else none
    | .atNode, nodes, i => nodes[i]?
    | .known, m, p => some (decide (p ∈ m.solved))
    | .idAt, xs, i => xs[i]?.map TypeId.mk
    | .paramAt, ps, i => ps[i]?
    | .sizeEq, x, y => some (decide (x = y))
    | .sizeNe, x, y => some (decide (x ≠ y))
    | .modeEq, x, y => some (decide (x = y))
    | .wordEq, x, y => some (decide (x = y))
    | .boolEq, x, y => some (decide (x = y))
    | .slotsEq, x, y => some (decide (x.slots = y.slots))
    | .lookup, sigs, p => some (rowAt sigs p)
    | .rows, x, y => some (x, y)
    | .nodeEq, x, y => some (decide (x = y))
  invoke := make
  select := select
  collect := Empty.elim
  elements := Empty.elim

end Blood.Compiler.Infer.Unify.Source
