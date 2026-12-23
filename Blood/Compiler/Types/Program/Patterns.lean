import Blood.Compiler.Types.Program.Core

namespace Blood.Compiler.Types.Program
open Prove.Source (Environment)
open Surface (Expr)

/-- Keep the explicit `..` in patterns that ignore other fields. -/
inductive Tail where
  /-- Only the named fields. -/
  | done
  /-- Explicit wildcard suffix. -/
  | rest

/-- Ways a single type ID is extracted by a pattern. -/
inductive Element where
  /-- Slice element. -/
  | slice
  /-- Array element without the length. -/
  | array
  /-- SIMD lane without the width. -/
  | simd
  /-- Buffer element. -/
  | buf
  /-- Shared target. -/
  | view
  /-- Exclusive target. -/
  | mut

/-- Access either signature form. -/
inductive Callable where
  /-- Function. -/
  | fn
  /-- Closure. -/
  | closure

/-- Bindings contributed by a single TyNode pattern. -/
inductive Node : Scope → Type where
  /-- Ignore the node. -/
  | any : Node []
  /-- Test the constructor alone. -/
  | test (t : Tag) : Node []
  /-- Bind the entire node. -/
  | whole (x : String) : Node [(x, .node)]
  /-- Signedness and bit count. -/
  | int (s b : String) : Node [(s, .bool), (b, .byte)]
  /-- Nominal type arguments. -/
  | args (name : String) (tail : Tail) : Node [(name, .ids)]
  /-- Nominal dependency path. -/
  | path : Node [("slot", .path)]
  /-- Variant ordinal. -/
  | index (name : String) : Node [(name, .word)]
  /-- Product items. -/
  | items (name : String) : Node [(name, .ids)]
  /-- Element or lane only. -/
  | elem (how : Element) (name : String) : Node [(name, .tid)]
  /-- Length and element. -/
  | array (n x : String) : Node [(n, .word), (x, .tid)]
  /-- Lane and width. -/
  | simd (x n : String) : Node [(x, .tid), (n, .word)]
  /-- Array length only. -/
  | len : Node [("len", .word)]
  /-- SIMD width only. -/
  | width : Node [("width", .word)]
  /-- Function parameters. -/
  | params (name : String) : Node [(name, .params)]
  /-- Closure parameters and the failure bit. -/
  | closure (name flag : String) : Node [(name, .params), (flag, .bool)]
  /-- Function or closure, including the return ID. -/
  | signature (kind : Callable) (tail : Tail) : Node [("params", .params), ("ret", .tid)]
  /-- Alternatives must introduce identical names in identical order. -/
  | alt {Δ} (l r : Node Δ) : Node Δ

/-- Leave explicit field ignores in the source tree. -/
def Tail.fields : Tail → Surface.Fields
  | .done => .nil
  | .rest => .rest

/-- The element field has a different name in SIMD vectors. -/
def Element.source : Element → Tag × String
  | .slice => (.slice, "elem")
  | .array => (.array, "elem")
  | .simd => (.simd, "lane")
  | .buf => (.buf, "elem")
  | .view => (.view, "elem")
  | .mut => (.mut, "elem")

/-- Source constructor of a callable. -/
def Callable.source : Callable → Tag
  | .fn => .fn
  | .closure => .closure

/-- One-field record pattern. -/
def bindField (t : Tag) (field name : String) (tail : Tail := .done) : Expr :=
  .record (ctor t) (.cons field (.var name) tail.fields)

/-- Two-field record pattern. -/
def bindPair (t : Tag) (a b x y : String) (tail : Tail := .done) : Expr :=
  .record (ctor t) (.cons a (.var x) (.cons b (.var y) tail.fields))

/-- Render every pattern, including aliases and field order. -/
def Node.erase {Δ} : Node Δ → Expr
  | .any => .var "_"
  | .test t => ctor t
  | .whole name => .var name
  | .int s b => bindPair .int "signed" "bits" s b
  | .args x tail => bindField .named "args" x tail
  | .path => bindField .named "slot" "slot" .rest
  | .index x => bindField .variant "variant" x .rest
  | .items x => bindField .tuple "items" x
  | .elem how x => bindField how.source.1 how.source.2 x
  | .array n x => bindPair .array "len" "elem" n x
  | .simd x n => bindPair .simd "lane" "width" x n
  | .len => bindField .array "len" "len" .rest
  | .width => bindField .simd "width" "width" .rest
  | .params x => bindField .fn "params" x .rest
  | .closure x f => bindPair .closure "params" "forwards_fails" x f .rest
  | .signature k tail => bindPair k.source "params" "ret" "params" "ret" tail
  | .alt l r => .binary .bitOr l.erase r.erase

/-- Extract an element only from the requested constructor. -/
def Element.get : Element → Ty → Option Nat
  | .slice, .slice i | .array, .array _ i | .simd, .simd i _ |
    .buf, .buf i | .view, .view i | .mut, .mut i => some i
  | .slice, _ | .array, _ | .simd, _ | .buf, _ | .view, _ | .mut, _ => none

/-- Pattern matching returns a statically typed environment on success. -/
def Node.select {Δ} : Node Δ → Ty → Option (Environment Value Δ)
  | .any, _ => some ()
  | .test t, v => if tag v = t then some () else none
  | .whole _, v => some (v, ())
  | .int .., v => match v with
    | .int s b => some (s, b, ())
    | _ => none
  | .args .., v => match v with
    | .named _ _ xs => some (xs, ())
    | _ => none
  | .path, v => match v with
    | .named slots f _ => some (⟨slots, f⟩, ())
    | _ => none
  | .index _, v => match v with
    | .variant _ _ i => some (i, ())
    | _ => none
  | .items _, v => match v with
    | .tuple xs => some (xs, ())
    | _ => none
  | .elem how _, v => (how.get v).map (·, ())
  | .array .., v => match v with
    | .array n x => some (n, x, ())
    | _ => none
  | .simd .., v => match v with
    | .simd x n => some (x, n, ())
    | _ => none
  | .len, v => match v with
    | .array n _ => some (n, ())
    | _ => none
  | .width, v => match v with
    | .simd _ n => some (n, ())
    | _ => none
  | .params _, v => match v with
    | .fn ps _ => some (ps, ())
    | _ => none
  | .closure .., v => match v with
    | .closure ps _ f => some (ps, f, ())
    | _ => none
  | .signature k _, v => match k, v with
    | .fn, .fn ps r | .closure, .closure ps r _ => some (ps, r, ())
    | .fn, _ | .closure, _ => none
  | .alt l r, v => l.select v <|> r.select v

end Blood.Compiler.Types.Program
