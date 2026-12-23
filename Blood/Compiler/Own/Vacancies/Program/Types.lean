import Blood.Compiler.Own.Vacancies.Paths
import Blood.Compiler.Own.Export
import Blood.Prove.Source.Typed.Control.Eval

namespace Blood.Compiler.Own.Vacancies.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning)
open Prove.Source.Typed.Control (Actions Routine Runtime Stmt)

/-- First-order types used by the vacancy routines. The CFG, cursor,
mode, slabs and domain records project to the columns used by the code. -/
inductive Kind where
  /-- Scalar Boolean. -/
  | bool
  /-- Unsigned position or length. -/
  | size
  /-- Ownership path ordinal. -/
  | path
  /-- Owning operation ordinal. -/
  | op
  /-- Guard loan ordinal. -/
  | loan
  /-- Mode-assigned value identity. -/
  | value
  /-- CFG place ordinal. -/
  | placeId
  /-- CFG temporary ordinal. -/
  | temp
  /-- CFG path ordinal. -/
  | pathId
  /-- The projected CFG. -/
  | cfg
  /-- CFG place row. -/
  | place
  /-- Place column. -/
  | places
  /-- One CFG projection. -/
  | step
  /-- CFG projection vector. -/
  | steps
  /-- CFG-to-ownership map. -/
  | mapping
  /-- Domain including the map. -/
  | domains
  /-- Mode analysis including the temp identities. -/
  | mode
  /-- Index identities. -/
  | values
  /-- Vacancy record. -/
  | row
  /-- Vacancy list. -/
  | rows
  /-- Vacancy list for each block. -/
  | blocks
  /-- Block input slabs. -/
  | slabs
  /-- Flow cursor with the current vacancy list. -/
  | cursor
deriving DecidableEq

/-- Type names for explicit declarations. -/
def spell : Kind → Surface.Ty
  | .bool => .named "bool"
  | .size => .named "u64"
  | .path => .named "OwnPathId"
  | .op => .named "blood.cfg.OpId"
  | .loan => .named "blood.cfg.LoanId"
  | .value => .named "ValId"
  | .placeId => .named "blood.cfg.PlaceId"
  | .temp => .named "blood.cfg.TempId"
  | .pathId => .named "blood.cfg.PathId"
  | .cfg => .named "blood.cfg.Cfg"
  | .place => .named "blood.cfg.Place"
  | .places => .app "Vec" (.named "blood.cfg.Place")
  | .step => .named "blood.cfg.Step"
  | .steps => .app "Vec" (.named "blood.cfg.Step")
  | .mapping => .app "Vec" (.named "OwnPathId")
  | .domains => .named "BodyDomains"
  | .mode => .named "ModeResult"
  | .values => .app "Vec" (.named "ValId")
  | .row => .named "Vacancy"
  | .rows => .app "Vec" (.named "Vacancy")
  | .blocks => .app "Vec" (.app "Vec" (.named "Vacancy"))
  | .slabs => .named "FlowSlabs"
  | .cursor => .named "StateCursor"

/-- Distinct ordinal kinds keep the underlying natural indices of the graph bridge. -/
abbrev Value : Kind → Type
  | .bool => Bool
  | .size | .temp | .placeId | .pathId => Nat
  | .path => Id
  | .op => OpId
  | .loan => LoanId
  | .value => ValueId
  | .cfg | .places => List Binding
  | .place => Binding
  | .step => Step Nat
  | .steps => List (Step Nat)
  | .mapping | .domains => List Id
  | .mode | .values => List ValueId
  | .row => Row
  | .rows | .cursor => List Row
  | .blocks | .slabs => List (List Row)

/-- Typed declaration and local bindings. -/
abbrev Scope := List (String × Kind)

/-- Compare two witnesses. -/
abbrev sameArgs : Scope := [("a", .row), ("b", .row)]

/-- Compare a witness to an erased path with its value sequence. -/
abbrev slotArgs : Scope := [("v", .row), ("path", .path), ("at", .values)]

/-- Access the path map. -/
abbrev pathArgs : Scope := [("g", .cfg), ("d", .domains), ("p", .placeId)]

/-- Access all the index value identifiers for a place. -/
abbrev indicesArgs : Scope := [("g", .cfg), ("m", .mode), ("place", .placeId)]

/-- Cursor-mutating refill. -/
abbrev refillArgs : Scope :=
  [("g", .cfg), ("d", .domains), ("m", .mode), ("cur", .cursor), ("dst", .placeId)]

/-- Worklist entry merge. -/
abbrev joinArgs : Scope :=
  [("slabs", .slabs), ("block", .size), ("src", .rows), ("first", .bool)]

/-- The record constructor retains the declared field order. -/
abbrev fields : Scope :=
  [("path", .path), ("guard_loan", .loan), ("take_op", .op), ("at", .values), ("maybe", .bool)]

/-- The constructor is the only non-function application. -/
inductive Call : Scope → Kind → Type where
  /-- Match all the key fields. -/
  | same : Call sameArgs .bool
  /-- Match only the slot. -/
  | slot : Call slotArgs .bool
  /-- Look up the erased place. -/
  | path : Call pathArgs .path
  /-- Project the value identities. -/
  | indices : Call indicesArgs .values
  /-- Construct the five-field record. -/
  | make : Call fields .row

/-- Constants. -/
inductive Const : Kind → Type where
  /-- Zero length. -/
  | zero : Const .size
  /-- A Boolean constant. -/
  | flag (v : Bool) : Const .bool
  /-- Empty keep buffer. -/
  | rows : Const .rows
  /-- Empty index buffer. -/
  | values : Const .values

/-- Named fields and unary vector operations. -/
inductive Unary : Kind → Kind → Type where
  /-- Boolean complement. -/
  | neg : Unary .bool .bool
  /-- Ownership path. -/
  | path : Unary .row .path
  /-- Guard. -/
  | loan : Unary .row .loan
  /-- Operation. -/
  | op : Unary .row .op
  /-- Index identities. -/
  | indices : Unary .row .values
  /-- Uncertainty flag. -/
  | maybe : Unary .row .bool
  /-- Read one record by value. -/
  | clone : Unary .row .row
  /-- Read one index vector by value. -/
  | copy : Unary .values .values
  /-- Number of vacancies. -/
  | count : Unary .rows .size
  /-- Number of indices. -/
  | length : Unary .values .size
  /-- The CFG's place column. -/
  | places : Unary .cfg .places
  /-- Place ordinal accessor. -/
  | placeIndex : Unary .placeId .size
  /-- Temporary ordinal accessor. -/
  | tempIndex : Unary .temp .size
  /-- CFG path ordinal accessor. -/
  | pathIndex : Unary .pathId .size
  /-- Place key. -/
  | cfgPath : Unary .place .pathId
  /-- Project the steps. -/
  | steps : Unary .place .steps
  /-- The mapping from the ownership domains. -/
  | mapping : Unary .domains .mapping
  /-- Index value table in the mode result. -/
  | temps : Unary .mode .values
  /-- Current vacancies. -/
  | current : Unary .cursor .rows
  /-- Full block table. -/
  | blocks : Unary .slabs .blocks

/-- Equality on the types with an Eq instance in the procedures. -/
inductive Comparable : Kind → Type where
  /-- Length comparison. -/
  | size : Comparable .size
  /-- Compare paths. -/
  | path : Comparable .path
  /-- Compare loans. -/
  | loan : Comparable .loan
  /-- Compare operations. -/
  | op : Comparable .op
  /-- Ordered vector equality. -/
  | values : Comparable .values

/-- Indexed reads and comparisons. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- An equality test. -/
  | eq {k} (t : Comparable k) : Binary k k .bool
  /-- Strictly positive count test. -/
  | gt : Binary .size .size .bool
  /-- CFG column view. -/
  | viewPlace : Binary .cfg .placeId .place
  /-- Access a place. -/
  | place : Binary .places .size .place
  /-- Access an ownership path. -/
  | path : Binary .mapping .size .path
  /-- Access an index value. -/
  | index : Binary .values .size .value
  /-- Access a block. -/
  | block : Binary .blocks .size .rows
  /-- Access a witness. -/
  | witness : Binary .rows .size .row

/-- A successful match introduces the temporary under the original field name. -/
inductive Pattern : Kind → Scope → Type where
  /-- Indexed element projection. -/
  | element : Pattern .step [("at", .temp)]

/-- Pair each iteration form with its actual element type. -/
inductive Collection : Kind → Kind → Type where
  /-- Vacancy buffer. -/
  | rows : Collection .row .rows
  /-- CFG steps. -/
  | steps : Collection .step .steps

end Blood.Compiler.Own.Vacancies.Program
