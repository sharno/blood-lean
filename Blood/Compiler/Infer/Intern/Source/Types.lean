import Blood.Compiler.Infer.Intern.Correct
import Blood.Prove.Source.Typed.Control.Eval

namespace Blood.Compiler.Infer.Intern.Source
open Prove.Source (Environment Ref)
open Prove.Source.Typed (Language Meaning)

/-- Calls can be linked independently. The interpretation keeps each
mutable argument even for an import that only populates the index. -/
structure Library where
  /-- The same hash function for probing and placement. -/
  hash : Hash
  /-- First linear hit, or no hit. -/
  find : List Ty → Ty → Option (Option TypeId)
  /-- Search the current bucket vector. -/
  probe : List Ty → Storage → Key → Option Answer
  /-- Insert one physical row. -/
  place : Frame → TypeId → Option Buckets
  /-- Allocate and rehash. -/
  grow : List Ty → Storage → Nat → Option Storage
  /-- Account for shrink and external appends. -/
  sync : List Ty → Storage → Option (Mode × Storage)
  /-- Record a new node already appended by the caller. -/
  record : List Ty → Storage → UInt64 → Nat → Nat → Option Storage

/-- The implementation to which the source proof reduces each import. -/
def model (hash : Hash) : Library where
  hash := hash
  find := fun ns row => some (linear ns row)
  probe := fun ns ix q => (Frame.mk ns ix.hashes ix.buckets).probe q
  place := Frame.placeAt
  grow := Intern.grow
  sync := Intern.sync hash
  record := Intern.record

/-- The signatures distinguish a hash from a counter and a bucket
candidate from a physical ID even where their machine widths coincide. -/
inductive Kind where
  /-- Decisions and mode. -/
  | bool
  /-- Offsets, counters and lengths. -/
  | size
  /-- Candidate stored as a u32. -/
  | word
  /-- Hash stored as a u64. -/
  | hash
  /-- A structural key. -/
  | node
  /-- Public result ordinal. -/
  | ty
  /-- Physical type vector. -/
  | nodes
  /-- The caller's body table. -/
  | types
  /-- The three interner columns. -/
  | ix
  /-- Cached hashes. -/
  | hashes
  /-- Open-addressed table. -/
  | buckets
  /-- An occupied or free bucket. -/
  | maybe
  /-- Result of a structural search. -/
  | found
  /-- Optional row ID together with its bucket. -/
  | answer
deriving DecidableEq

/-- Written types and qualifiers. -/
def spell : Kind → Surface.Ty
  | .bool => .named "bool"
  | .size => .named "u64"
  | .word => .named "u32"
  | .hash => .named "u64"
  | .node => .named "TyNode"
  | .ty => .named "TyId"
  | .nodes => .app "Vec" (.named "TyNode")
  | .types => .named "Types"
  | .ix => .named "TypeInterner"
  | .hashes => .app "Vec" (.named "u64")
  | .buckets => .app "Vec" (.app "Option" (.named "u32"))
  | .maybe => .app "Option" (.named "u32")
  | .found => .app "Option" (.named "u64")
  | .answer => .pair (.app "Option" (.named "u64")) (.named "u64")

/-- Both option types project to the same ID domain. The two
different conversions are still checked when executed. -/
abbrev Value : Kind → Type
  | .bool => Bool
  | .size => Nat
  | .word => TypeId
  | .hash => UInt64
  | .node => Ty
  | .ty => TypeId
  | .nodes => List Ty
  | .types => List Ty
  | .ix => Storage
  | .hashes => List UInt64
  | .buckets => Buckets
  | .maybe => Option TypeId
  | .found => Option TypeId
  | .answer => Answer

/-- Lexical declaration order. -/
abbrev Scope := List (String × Kind)

/-- Possible initial values of vectors, constants and absent results. -/
inductive Literal : Kind → Type where
  /-- Unsigned literal. -/
  | num (value : Nat) : Literal .size
  /-- Mode constant. -/
  | bool (value : Bool) : Literal .bool
  /-- Linear cutoff. -/
  | limit : Literal .size
  /-- No cached hashes. -/
  | hashes : Literal .hashes
  /-- No buckets. -/
  | buckets : Literal .buckets
  /-- Initial empty bucket. -/
  | vacant : Literal .maybe
  /-- No row found. -/
  | absent : Literal .found

/-- Unary operations of the eight interner declarations. -/
inductive Unary : Kind → Kind → Type where
  /-- Physical vector. -/
  | nodes : Unary .types .nodes
  /-- Cached hashes. -/
  | hashes : Unary .ix .hashes
  /-- Bucket vector. -/
  | buckets : Unary .ix .buckets
  /-- Indexed count. -/
  | indexed : Unary .ix .size
  /-- Physical row count. -/
  | length : Unary .nodes .size
  /-- Physical hash count. -/
  | count : Unary .hashes .size
  /-- Physical bucket count. -/
  | capacity : Unary .buckets .size
  /-- Structural clone. -/
  | clone : Unary .node .node
  /-- Hash one key. -/
  | hash : Unary .node .hash
  /-- Widen candidate. -/
  | widen : Unary .word .size
  /-- Narrow candidate. -/
  | narrow : Unary .size .word
  /-- Public ordinal. -/
  | ordinal : Unary .size .ty
  /-- Fill a bucket. -/
  | occupied : Unary .word .maybe
  /-- Linear hit. -/
  | present : Unary .size .found
  /-- Explicit u64 hit. -/
  | explicit : Unary .size .found

/-- Infix operators and binary calls. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Increment. -/
  | plus : Binary .size .size .size
  /-- Form the mask. -/
  | minus : Binary .size .size .size
  /-- Load or capacity scaling. -/
  | times : Binary .size .size .size
  /-- Wrap after an increment. -/
  | mask : Binary .size .size .size
  /-- Low hash bits. -/
  | home : Binary .hash .size .size
  /-- Count equality. -/
  | eq : Binary .size .size .bool
  /-- Load or count comparison. -/
  | gt : Binary .size .size .bool
  /-- Threshold test. -/
  | lt : Binary .size .size .bool
  /-- Structural equality. -/
  | same : Binary .node .node .bool
  /-- Hash equality. -/
  | cached : Binary .hash .hash .bool
  /-- Physical row access. -/
  | row : Binary .nodes .size .node
  /-- Cached hash access. -/
  | hash : Binary .hashes .size .hash
  /-- Candidate access. -/
  | slot : Binary .buckets .size .maybe
  /-- Initialize every slot. -/
  | filled : Binary .size .maybe .buckets
  /-- Probe result. -/
  | pair : Binary .found .size .answer
  /-- First linear hit. -/
  | find : Binary .nodes .node .found

/-- Top-level imports whose arity is neither one nor two. -/
inductive Make : Scope → Kind → Type where
  /-- Constructor with empty defaults. -/
  | empty : Make [] .ix
  /-- Pure physical probe. -/
  | probe : Make [("nodes", .nodes), ("ix", .ix), ("node", .node), ("h", .hash)] .answer

/-- Cases of a bucket, linear result and probe pair. -/
inductive Pattern : Kind → Scope → Type where
  /-- No candidate. -/
  | gap : Pattern .maybe []
  /-- Physical ID before widening. -/
  | candidate : Pattern .maybe [("cand", .word)]
  /-- Successful hit before conversion to an ordinal. -/
  | found (name : String) : Pattern .found [(name, .size)]
  /-- Split one probe into its two outputs. -/
  | pair : Pattern .answer [("found", .found), ("slot", .size)]

end Blood.Compiler.Infer.Intern.Source
