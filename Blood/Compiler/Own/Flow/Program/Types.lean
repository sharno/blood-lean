import Blood.Compiler.Own.Flow.Formal
import Blood.Compiler.Own.Raw.Source.Lookup
import Blood.Compiler.Signature.Sources.Program.Language

namespace Blood.Compiler.Own.Flow.Program
open Overlap (Key)
open Raw (State)
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Routine Output Outcome)
open Surface (Expr)

/-- The slot walk preserves the reason for stopping until the catch lookup. -/
inductive CollapsedPath where
  /-- All retained projections were present. -/
  | exact (atId : Id)
  /-- The next retained projection had no child. -/
  | prefixOnly (atId : Id)
  deriving DecidableEq

/-- Both alternatives carry the deepest reachable path. -/
def CollapsedPath.path : CollapsedPath → Id
  | .exact i | .prefixOnly i => i

/-- Keep the existing physical tree types and add the fields
accessed by loan classification. -/
inductive Kind where
  /-- Reuse the ordinal, step, and table types of the constructor. -/
  | raw (k : Raw.Source.Kind)
  /-- Borrow classification at the flow level. -/
  | handle
  /-- Handle classifications indexed by OwnPathId. -/
  | handles
  /-- BodyDomains projected to the tree and path_handle columns. -/
  | domains
  /-- The loan's access kind. -/
  | loan
  /-- Parameter origin for a signature. -/
  | origin
  /-- A completed or truncated walk. -/
  | collapsed
deriving DecidableEq

/-- Preserve local and parameter types in erasure. -/
def spell : Kind → Surface.Ty
  | .raw k => Raw.Source.spell k
  | .handle => .named "HandleKind"
  | .handles => .app "Vec" (.named "HandleKind")
  | .domains => .named "BodyDomains"
  | .loan => .named "blood.LoanKind"
  | .origin => .named "blood.OriginSource"
  | .collapsed => .named "CollapsedPath"

/-- In particular the formal input number is a u32, while path
indices resolve to the existing Id type. -/
abbrev Value : Kind → Type
  | .raw k => Raw.Source.Value k
  | .handle => Handle
  | .handles => List Handle
  | .domains => Domains
  | .loan => LoanKind
  | .origin => Signature.Sources.Origin
  | .collapsed => CollapsedPath

/-- Variable bindings. -/
abbrev Scope := List (String × Kind)

/-- Constant expressions with the two distinct spellings of None. -/
inductive Const : Kind → Type where
  /-- Existing ordinary constants. -/
  | raw {k} (c : Raw.Source.Const k) : Const (.raw k)
  /-- Index zero. -/
  | zero : Const (.raw .size)
  /-- True. -/
  | yes : Const (.raw .bool)
  /-- Storage when a handle classification is missing. -/
  | storage : Const .handle
  /-- A view in a direct equality. -/
  | view : Const .handle

/-- The typed projections for read-only traversal. -/
inductive Unary : Kind → Kind → Type where
  /-- Import a pure access or widening conversion. -/
  | raw {a b} (op : Raw.Source.Unary a b) : Unary (.raw a) (.raw b)
  /-- The loop ran to completion. -/
  | exact : Unary (.raw .pathId) .collapsed
  /-- The loop exited on a missing step. -/
  | prefixOnly : Unary (.raw .pathId) .collapsed
  /-- Path tree. -/
  | tree : Unary .domains (.raw .tree)
  /-- Per-path classifications. -/
  | handles : Unary .domains .handles
  /-- Size before a checked index. -/
  | count : Unary .handles (.raw .size)
  /-- Immutable path table. -/
  | paths : Unary (.raw .tree) (.raw .paths)
  /-- Immutable edge map. -/
  | children : Unary (.raw .tree) (.raw .edges)
  /-- Immediate predecessor. -/
  | up : Unary (.raw .row) (.raw .optional)
  /-- The typed ordinal of a formal. -/
  | localId : Unary (.raw .size) (.raw .localId)
  /-- CFG root constructor. -/
  | localRoot : Unary (.raw .localId) (.raw .root)
  /-- Clone a step vector when constructing an origin. -/
  | clone : Unary (.raw .steps) (.raw .steps)

/-- Binary operations on paths, columns and records. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Existing two-argument operations. -/
  | raw {a b c} (op : Raw.Source.Binary a b c) : Binary (.raw a) (.raw b) (.raw c)
  /-- Index into a projection sequence. -/
  | step : Binary (.raw .steps) (.raw .size) (.raw .step)
  /-- Index into path_handle. -/
  | handle : Binary .handles (.raw .size) .handle
  /-- Edge lookup, with absence as a successful result. -/
  | lookup : Binary (.raw .edges) (.raw .edge) (.raw .optional)
  /-- Compare two classifications. -/
  | same : Binary .handle .handle (.raw .bool)
  /-- Construct an origin with the same vocabulary as the merger. -/
  | make (tag : Signature.Sources.Program.Tag) : Binary (.raw .word) (.raw .steps) .origin

/-- Loop guard and tag tests. -/
inductive Pattern : Kind → Scope → Type where
  /-- Both outcomes expose the same id binding. -/
  | path : Pattern .collapsed [("p", .raw .pathId)]
  /-- The three reference tags. -/
  | reference : Pattern .handle []
  /-- The read-only loan variant. -/
  | view : Pattern .loan []
  /-- An element projection. -/
  | element : Pattern (.raw .step) []
  /-- The two walks use qualified and inferred spellings of Some. -/
  | present (t : Test) : Pattern (.raw .optional) [("value", .raw .pathId)]

/-- Parameter order of the plain projection walk. -/
abbrev extendArgs : Scope := [("d", .domains), ("base", .raw .pathId), ("steps", .raw .steps)]

/-- A projection walk with a caller-supplied starting offset. -/
abbrev suffixArgs : Scope := extendArgs ++ [("start", .raw .size)]

/-- Parameter order of both ancestor queries and the handle lookup. -/
abbrev pathArgs : Scope := [("d", .domains), ("path", .raw .pathId)]

/-- Parameter order of formal lookup and both forwarding queries. -/
abbrev formalArgs : Scope := [("d", .domains), ("input", .raw .word), ("steps", .raw .steps)]

/-- Choice between slot address and ordinary access. -/
abbrev heldArgs : Scope :=
  [("domains", .domains), ("input", .raw .word), ("steps", .raw .steps), ("slot_addr", .raw .bool)]

/-- The acyclic set of dependencies for the entry point. -/
inductive Call : Scope → Kind → Type where
  /-- Lower-level lookup checked alongside interning. -/
  | rootOpt : Call [("tree", .raw .tree), ("root", .raw .root)] (.raw .optional)
  /-- Reference classification. -/
  | isRef : Call [("hk", .handle)] (.raw .bool)
  /-- Classify one path. -/
  | pathHandle : Call pathArgs .handle
  /-- Upward walk. -/
  | behind : Call pathArgs (.raw .bool)
  /-- Flow wrapper around rootOpt. -/
  | root : Call [("d", .domains), ("root", .raw .root)] (.raw .optional)
  /-- Collapse repeated elements, retaining the completion tag. -/
  | collapseFrom : Call suffixArgs .collapsed
  /-- Apply successive projections. -/
  | extend : Call extendArgs (.raw .optional)
  /-- Look up one argument. -/
  | locate : Call formalArgs (.raw .optional)
  /-- Check for forwarding in the requested mode. -/
  | via (access : Access) : Call formalArgs (.raw .bool)
  /-- Select the matching forwarding query. -/
  | held : Call heldArgs (.raw .bool)

/-- The only coalescing operation unpacks an optional path id. -/
inductive Optional : Kind → Kind → Type where
  /-- A present id, or an early exit. -/
  | path : Optional (.raw .optional) (.raw .pathId)

end Blood.Compiler.Own.Flow.Program
