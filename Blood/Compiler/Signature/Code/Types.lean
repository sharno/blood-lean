import Blood.Compiler.Signature.Search.Accumulate
import Blood.Prove.Source.Typed.Block

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)

/-- Scalar and vector types of the immutable signature queries. -/
inductive Kind where
  /-- A condition or the through argument. -/
  | bool
  /-- A u64 index or length. -/
  | size
  /-- A u32 formal argument number. -/
  | input
  /-- A derived comparison result. -/
  | order
  /-- One projected step. -/
  | step
  /-- A vector of steps. -/
  | steps
  /-- One formal parameter path. -/
  | path
  /-- A path vector. -/
  | paths
  /-- Candidate indices in the compaction stack. -/
  | indices
  /-- A move-only local between two replacements. -/
  | transfer
deriving DecidableEq

/-- The exact public spelling, preserving distinct numeric widths. -/
def spell : Kind → Surface.Ty
  | .bool => .named "bool"
  | .size => .named "u64"
  | .input => .named "u32"
  | .order => .named "std.Ordering"
  | .step => .named "blood.PathStep"
  | .steps => .app "Vec" (.named "blood.PathStep")
  | .path => .named "blood.ParamPath"
  | .paths => .app "Vec" (.named "blood.ParamPath")
  | .indices => .app "Vec" (.named "u64")
  | .transfer => .named "blood.ParamPath"

/-- Input and step ordinals are parametric naturals. No arithmetic on
u32 fields occurs here. Index computations check their own width. -/
abbrev Value : Kind → Type
  | .bool => Bool
  | .size | .input => Nat
  | .order => Ordering
  | .step => Key
  | .steps => List Key
  | .path => ParamPath
  | .paths => List ParamPath
  | .indices => List Nat
  | .transfer => Option ParamPath

/-- Scope in lexical lookup order. -/
abbrev Scope := List (String × Kind)

/-- Formal parameter pair. -/
abbrev pair (k : Kind) : Scope := [("a", k), ("b", k)]

/-- The explicit comparison bound has its own public name. -/
abbrev bounded (n : String) : Scope := pair .steps ++ [(n, .size)]

/-- Main binary search or plain containment query. -/
abbrev query : Scope := [("set", .paths), ("p", .path)]

/-- Prefix search formals. -/
abbrev subquery : Scope :=
  [("set", .paths), ("hi_in", .size), ("input", .input), ("steps", .steps), ("plen", .size)]

/-- Full query at an already computed insertion position. -/
abbrev positioned : Scope := query ++ [("pos", .size), ("through", .bool)]

/-- Path pair and subsumption mode. -/
abbrev relation : Scope := pair .path ++ [("through", .bool)]

/-- Typed module calls. No implicit prefix-bounding arguments. -/
inductive Call : Scope → Kind → Type where
  /-- Compare every step, with equality of lengths. -/
  | stepsEq : Call (pair .steps) .bool
  /-- Match the full left vector at the start of the right one. -/
  | starts : Call (pair .steps) .bool
  /-- Compare up to n steps without breaking ties on length. -/
  | compareN : Call (bounded "n") .order
  /-- Order two full step vectors. -/
  | stepsCmp : Call (pair .steps) .order
  /-- Match a prefix of a specified length. -/
  | prefixEq : Call (bounded "n") .bool
  /-- Strict comparison with the first plen steps. -/
  | prefixBefore : Call (bounded "plen") .bool
  /-- Test same input and prefix. -/
  | covers : Call (pair .path) .bool
  /-- Order on full paths. -/
  | before : Call (pair .path) .bool
  /-- Three-way comparator passed to sorting. -/
  | pathCmp : Call (pair .path) .order
  /-- Full equality. -/
  | pathEq : Call (pair .path) .bool
  /-- Full-vector binary search. -/
  | lower : Call query .size
  /-- Prefix-key binary search. -/
  | lowerPrefix : Call subquery .size
  /-- Subsumption by one of the existing keys. -/
  | atPos : Call positioned .bool
  /-- Direct comparison with one path. -/
  | subsumes : Call relation .bool

/-- Exactly one name for each signature, including helper dependencies. -/
def Call.name : {Γ : Scope} → {k : Kind} → Call Γ k → String
  | _, _, .stepsEq => "sg_steps_eq"
  | _, _, .starts => "sg_steps_prefix"
  | _, _, .compareN => "steps_cmp_prefix"
  | _, _, .stepsCmp => "sg_steps_cmp"
  | _, _, .prefixEq => "sg_steps_prefix_eq"
  | _, _, .prefixBefore => "sg_steps_prefix_before"
  | _, _, .covers => "sg_covers"
  | _, _, .before => "sg_path_before"
  | _, _, .pathCmp => "sg_path_cmp"
  | _, _, .pathEq => "sg_path_eq"
  | _, _, .lower => "sg_lower_bound"
  | _, _, .lowerPrefix => "sg_lower_bound_prefix"
  | _, _, .atPos => "sg_path_subsumed_at"
  | _, _, .subsumes => "sg_subsumes"

/-- Execute a call in its formal environment or signal failure. -/
abbrev Calls := {Γ : Scope} → {k : Kind} → Call Γ k → Environment Value Γ → Option (Value k)

/-- A library with no mutual recursion. A missing dependency returns
none, so a successful proof must supply each needed implementation. -/
def empty : Calls := fun _ _ => none

/-- The step Eq method has a separate source definition. -/
abbrev Equality := Key → Key → Option Bool

end Blood.Compiler.Signature.Code
