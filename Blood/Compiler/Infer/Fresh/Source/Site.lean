import Blood.Compiler.Infer.Table
import Blood.Prove.Source.Typed.Block

namespace Blood.Compiler.Infer.Fresh.Site
open Prove.Source.Typed (Language Meaning Function)

/-- Every variant of ExpectOrigin has a site. Unused indices and the
InferVar payload are covered by the source rest patterns. -/
inductive Tag where
  /-- Function return. -/
  | result
  /-- Binding annotation. -/
  | binding
  /-- Place expression. -/
  | place
  /-- Slot expectation. -/
  | slot
  /-- Field value. -/
  | field
  /-- Argument position. -/
  | param
  /-- Source record of an update. -/
  | updateBase
  /-- Callback argument position. -/
  | callbackParam
  /-- Callback result. -/
  | callbackResult
  /-- Branch join. -/
  | branch
  /-- Break expression. -/
  | loopBreak
  /-- Implementation declaration. -/
  | declaredImpl
  /-- Index expression. -/
  | index
  /-- Reference to an inference variable. -/
  | inferVar
deriving DecidableEq

/-- Pattern spelling and presence of the explicit rest pattern. -/
def Tag.syntaxOf : Tag → String × Surface.Fields
  | .result => ("Return", .nil)
  | .binding => ("Binding", .nil)
  | .place => ("Place", .nil)
  | .slot => ("Slot", .nil)
  | .field => ("Field", .nil)
  | .param => ("Param", .rest)
  | .updateBase => ("UpdateBase", .nil)
  | .callbackParam => ("CallbackParam", .rest)
  | .callbackResult => ("CallbackResult", .nil)
  | .branch => ("Branch", .nil)
  | .loopBreak => ("LoopBreak", .nil)
  | .declaredImpl => ("DeclaredImpl", .nil)
  | .index => ("Index", .nil)
  | .inferVar => ("InferVar", .rest)

/-- The source uses one field from each expectation. -/
inductive Kind where
  /-- Predicate type. -/
  | bool
  /-- Range type. -/
  | size
  /-- Expectation to inspect. -/
  | origin
  /-- Source position. -/
  | site
deriving DecidableEq

/-- Each arm binds the same single local. -/
inductive Pattern : Kind → List (String × Kind) → Type where
  /-- Test a variant and extract the location. -/
  | tag (t : Tag) : Pattern .origin [("site", .site)]

/-- The only operation besides pattern matching is a lexical read. -/
abbrev language : Language where
  Kind := Kind
  spell := fun
    | .origin => .named "ExpectOrigin"
    | .site => .named "blood.Site"
    | .bool => .named "bool"
    | .size => .named "u64"
  truth := .bool
  size := .size
  Const := fun _ => Empty
  Unary := fun _ _ => Empty
  Binary := fun _ _ _ => Empty
  Call := fun _ _ => Empty
  name := Empty.elim
  Pattern := Pattern
  constant := Empty.elim
  unary := Empty.elim
  binary := Empty.elim
  pattern := fun
    | .tag .updateBase => .record (.implicitTag "UpdateBase") (.cons "site" (.var "site") .nil)
    | .tag t => .record (.field (.var "ExpectOrigin") t.syntaxOf.1)
        (.cons "site" (.var "site") t.syntaxOf.2)

/-- The tag chooses a branch. The projection of the provenance is
opaque to the code and stays intact. -/
abbrev Value : Kind → Type
  | .bool => Bool
  | .size | .site => Nat
  | .origin => Tag × Origin

/-- An unmatched pattern advances to the following arm. -/
abbrev meaning : Meaning language where
  Value := Value
  test := id
  boolean := id
  bound := id
  index := id
  constant := Empty.elim
  unary := Empty.elim
  binary := Empty.elim
  invoke := Empty.elim
  select := fun
    | .tag t, (actual, o) => if actual = t then some (o.site, ()) else none
  collect := Empty.elim
  elements := Empty.elim

/-- Written order matters when matching the parsed declaration. -/
def tags : List Tag :=
  [.result, .binding, .place, .slot, .field, .param, .updateBase, .callbackParam, .callbackResult,
    .branch, .loopBreak, .declaredImpl, .index, .inferVar]

/-- Complete checked method. -/
def code : Function language [("o", .origin)] .site :=
  ⟨.pub, "ExpectOrigin.site", .value (.casesOf (.var .head)
    (tags.foldr (fun t tail => .cons (.tag t) (.var .head) tail) .nil))⟩

set_option maxRecDepth 8192 in
theorem exact_site (t : Tag) (o : Origin) :
    code.body.run meaning ((t, o), ()) = some o.site := by
  cases t <;> rfl

end Blood.Compiler.Infer.Fresh.Site
