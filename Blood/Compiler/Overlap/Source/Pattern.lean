import Blood.Compiler.Overlap.Source.Spelling

namespace Blood.Compiler.Overlap.Source
open Blood.Prove.Source (Environment Ref resolve)
open Blood.Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Blood.Surface (Expr)

/-- The five discriminants before binding arguments. -/
inductive Form where
  /-- Record field. -/
  | field
  /-- Payload field. -/
  | variant
  /-- Array or slice. -/
  | element
  /-- Address indirection. -/
  | deref
  /-- Overlapping member. -/
  | unionField
deriving DecidableEq

/-- Unpack only the discriminant, ignoring any register. -/
def form {ι : Type} : Step ι → Form
  | .field _ => .field
  | .payload .. => .variant
  | .index _ => .element
  | .deref => .deref
  | .unionField _ => .unionField

/-- A tag match reads the BIR constructor before looking at any fields. -/
def birForm : Bir → Form
  | .field .. => .field
  | .variant .. => .variant
  | .index .. => .element
  | .deref .. => .deref
  | .unionField .. => .unionField

/-- The type of each pattern records all locals brought into scope. -/
inductive Pattern : Kind → Scope → Type where
  /-- Unconditional fallback. -/
  | any {k} : Pattern k []
  /-- Alternative patterns that introduce no bindings. -/
  | either {k} (a b : Pattern k []) : Pattern k []
  /-- Match both halves of the normalized step pair. -/
  | pair {Γ Δ} (a : Pattern key Γ) (b : Pattern key Δ) : Pattern .pair (Γ ++ Δ)
  /-- A record field in the shared module. -/
  | field (i : String) : Pattern key [(i, .ordinal)]
  /-- A tagged payload in the shared module. -/
  | variant (v i : String) : Pattern key [(v, .ordinal), (i, .ordinal)]
  /-- An unqualified constructor of PathStep. -/
  | tag (f : Form) : Pattern .self []
  /-- A field in the custom equality method. -/
  | selfField (i : String) : Pattern .self [(i, .ordinal)]
  /-- A union member in the custom equality method. -/
  | selfUnion (i : String) : Pattern .self [(i, .ordinal)]
  /-- An enum payload in the custom equality method. -/
  | selfVariant (v i : String) : Pattern .self [(v, .ordinal), (i, .ordinal)]
  /-- CFG pattern with no bindings. -/
  | cfgTag (f : Form) : Pattern (.step (.raw .cfg)) []
  /-- BIR pattern with no bindings. -/
  | birTag (f : Form) : Pattern (.step (.raw .bir)) []
  /-- CFG field. -/
  | cfgField : Pattern (.step (.raw .cfg)) [("index", .ordinal)]
  /-- CFG union field. -/
  | cfgUnion : Pattern (.step (.raw .cfg)) [("index", .ordinal)]
  /-- CFG enum payload. -/
  | cfgVariant : Pattern (.step (.raw .cfg)) [("variant", .ordinal), ("index", .ordinal)]
  /-- CFG element retains its temporary. -/
  | cfgIndex : Pattern (.step (.raw .cfg)) [("at", .temp)]
  /-- BIR field. -/
  | birField : Pattern (.step (.raw .bir)) [("field_idx", .field64)]
  /-- BIR union field. -/
  | birUnion : Pattern (.step (.raw .bir)) [("field_idx", .field64)]
  /-- BIR enum payload. -/
  | birVariant : Pattern (.step (.raw .bir)) [("variant_idx", .ordinal), ("field_idx", .field64)]
  /-- BIR element retains its register. -/
  | birIndex : Pattern (.step (.raw .bir)) [("index", .register)]
  /-- Test against an overlap verdict. -/
  | outcome (v : Verdict) : Pattern .verdict []

private def matchTag (yes : Bool) : Option (Env []) := if yes then some () else none

/-- Pattern selection, distinct from a runtime failure in an expression.
A successful payload match returns its typed environment. -/
def Pattern.select {k : Kind} {Δ : Scope} : Pattern k Δ → Value k → Option (Env Δ)
  | .any, _ => some ()
  | .either a b, v => a.select v <|> b.select v
  | .pair a b, (x, y) => do return Prove.Source.Typed.prepend (← a.select x) (← b.select y)
  | .field _, x => if let .field i := x then some (i, ()) else none
  | .variant .., x => if let .payload v i := x then some (v, i, ()) else none
  | .tag f, x => matchTag (decide (form x = f))
  | .selfField _, x => if let .field i := x then some (i, ()) else none
  | .selfUnion _, x => if let .unionField i := x then some (i, ()) else none
  | .selfVariant .., x => if let .payload v i := x then some (v, i, ()) else none
  | .cfgTag f, x => matchTag (decide (form x = f))
  | .birTag f, x => matchTag (decide (birForm x = f))
  | .cfgField, x => if let .field i := x then some (i, ()) else none
  | .cfgUnion, x => if let .unionField i := x then some (i, ()) else none
  | .cfgVariant, x => if let .payload v i := x then some (v, i, ()) else none
  | .cfgIndex, x => if let .index t := x then some (t, ()) else none
  | .birField, x => if let .field f _ := x then some (f, ()) else none
  | .birUnion, x => if let .unionField f _ := x then some (f, ()) else none
  | .birVariant, x => if let .variant v f _ := x then some (v.toNat, f, ()) else none
  | .birIndex, x => if let .index r _ _ := x then some (r, ()) else none
  | .outcome r, x => matchTag (decide (x = r))

/-- Common member spelling in PathStep and the CFG. -/
def Form.name : Form → String
  | .field => "Field"
  | .variant => "VariantField"
  | .element => "Element"
  | .deref => "Deref"
  | .unionField => "UnionField"

/-- BIR has distinct constructors for an index and a variant. -/
def Form.birName : Form → String
  | .field => "Field"
  | .variant => "Variant"
  | .element => "Index"
  | .deref => "Deref"
  | .unionField => "UnionField"

/-- Recover qualified patterns, preserving omitted fields. -/
def Pattern.erase {k : Kind} {Δ : Scope} : Pattern k Δ → Expr
  | .any => .var "_"
  | .either a b => .binary .bitOr a.erase b.erase
  | .pair a b => .pair a.erase b.erase
  | .field i => single (path "Field") (.var i)
  | .variant v i => Source.variant (path "VariantField") (.var v) (.var i)
  | .tag .element => .implicitTag "Element"
  | .tag .deref => .implicitTag "Deref"
  | .tag f => .record (.implicitTag f.name) .rest
  | .selfField i => single (.implicitTag "Field") (.var i)
  | .selfUnion i => single (.implicitTag "UnionField") (.var i)
  | .selfVariant v i => Source.variant (.implicitTag "VariantField") (.var v) (.var i)
  | .cfgTag .deref => cfg "Deref"
  | .cfgTag f => .record (cfg f.name) .rest
  | .birTag f => .record (bir f.birName) .rest
  | .cfgField => single (cfg "Field") (.var "index")
  | .cfgUnion => single (cfg "UnionField") (.var "index")
  | .cfgVariant => Source.variant (cfg "VariantField") (.var "variant") (.var "index")
  | .cfgIndex => .record (cfg "Element") (.cons "at" (.var "at") .nil)
  | .birField => .record (bir "Field") (.cons "field_idx" (.var "field_idx") .rest)
  | .birUnion => .record (bir "UnionField") (.cons "field_idx" (.var "field_idx") .rest)
  | .birVariant => .record (bir "Variant") (.cons "variant_idx" (.var "variant_idx")
      (.cons "field_idx" (.var "field_idx") .rest))
  | .birIndex => .record (bir "Index") (.cons "index" (.var "index") .rest)
  | .outcome r => verdict r

end Blood.Compiler.Overlap.Source
