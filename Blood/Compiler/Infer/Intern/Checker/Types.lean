import Blood.Compiler.Infer.Intern.Variable

namespace Blood.Compiler.Infer.Intern.Checker
open Fresh.Source (Unsupported)
open Prove.Source (Environment Ref)
open Prove.Source.Typed (Language Meaning)

/-- Only the inner IR interner is mutable on the early size path.
All other checker cache fields are retained as an arbitrary value. -/
structure Cache (σ : Type) where
  /-- Canonical IR storage. -/
  inner : Storage
  /-- Layout, signature and scratch caches. -/
  rest : σ

/-- The construct supplied by the count guard. -/
inductive Construct where
  /-- Malformed signature. -/
  | malformed

/-- Only the construct variant is built by sig_gap. -/
inductive Feature where
  /-- The construct that the signature code rejected. -/
  | construct (what : Construct)

/-- The diagnostic is independent of any input span. -/
inductive Site where
  /-- Whole input. -/
  | whole

/-- Signature-layer imports, with writes restricted to exactly the
arguments declared mutable by the imported function. -/
structure Library (σ : Type) where
  /-- Build the typed diagnostic. -/
  gap : Construct → Option Unsupported
  /-- The imported shape classifier guards the mutable layout cache. -/
  compound : Ty → Option Bool
  /-- Reject an overflowing type ordinal. -/
  rows : List Ty → Option (Except Unsupported Unit)
  /-- Check representation size before interning. -/
  size : List Ty → Cache σ → Ty → Option (Except Unsupported Unit × Cache σ)
  /-- Invoke the canonical IR interner. -/
  borrow : List Ty → Storage → Ty → Option Result

/-- A method returning either a typed failure or no value. -/
abbrev Verdict := Except Unsupported Unit

/-- The relevant checker, IR and diagnostic types. -/
inductive Kind where
  /-- Condition. -/
  | bool
  /-- Length or widened maximum. -/
  | size
  /-- Caller-owned mutable types. -/
  | types
  /-- Signature-layer index. -/
  | index
  /-- Requested key. -/
  | node
  /-- Returned physical ordinal. -/
  | ty
  /-- Construct tag in a diagnostic. -/
  | what
  /-- Diagnostic category. -/
  | feature
  /-- Location of a failure. -/
  | site
  /-- Structured exception. -/
  | error
  /-- Result of either validation call. -/
  | verdict
deriving DecidableEq

/-- Preserve Blood's module qualification even for the two index types. -/
def spell : Kind → Surface.Ty
  | .bool => .named "bool"
  | .size => .named "u64"
  | .types => .named "blood.Types"
  | .index => .named "TypeInterner"
  | .node => .named "blood.TyNode"
  | .ty => .named "blood.TyId"
  | .what => .named "blood.Construct"
  | .feature => .named "blood.Feature"
  | .site => .named "blood.Site"
  | .error => .named "blood.Unsupported"
  | .verdict => .unit

/-- The real table, opaque cache fields and precise diagnostic domain. -/
abbrev Value (σ : Type) : Kind → Type
  | .bool => Bool
  | .size => Nat
  | .types => List Ty
  | .index => Cache σ
  | .node => Ty
  | .ty => TypeId
  | .what => Construct
  | .feature => Feature
  | .site => Site
  | .error => Unsupported
  | .verdict => Verdict

/-- Lexical order of typed bindings. -/
abbrev Scope := List (String × Kind)

/-- Exactly the three row shapes that pass the outer size guard. -/
def aggregate : Ty → Bool
  | .array .. | .tuple .. | .simd .. => true
  | .unit | .never | .bool | .int .. | .float .. | .text | .named .. | .param ..
  | .slice .. | .buf .. | .fn .. | .closure .. | .view .. | .mut .. | .variant .. | .infer .. => false

end Blood.Compiler.Infer.Intern.Checker
