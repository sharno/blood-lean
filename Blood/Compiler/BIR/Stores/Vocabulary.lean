import Blood.Compiler.BIR.Stores.Model

namespace Blood.Compiler.BIR.Stores.Program
open Overlap (Bir)

/-- Types used by the guard and its callees. Keep local names in the BIR
module distinct from qualified names in the verifier. -/
inductive Kind where
  /-- Condition. -/
  | bool
  /-- Byte in the linearity table. -/
  | byte
  /-- Type, slot or narrowed diagnostic position. -/
  | word
  /-- Block, instruction or table index. -/
  | size
  /-- One BIR projection within the compiler namespace. -/
  | hop
  /-- Projections of a place. -/
  | hops
  /-- A BIR place. -/
  | place
  /-- Function in the BIR namespace. -/
  | fn
  /-- Qualified function in the verifier. -/
  | qualified
  /-- Function slots. -/
  | slots
  /-- One slot entry. -/
  | slot
  /-- Projected ownership metadata. -/
  | metadata
  /-- Linearity flags. -/
  | flags
  /-- Precomputed places. -/
  | places
  /-- Table of operation tags. -/
  | tags
  /-- One operation tag. -/
  | tag
  /-- BIR instruction. -/
  | inst
  /-- Active operation. -/
  | op
  /-- Reason for rejection. -/
  | rule
  /-- Origin is not observed in the error projection. -/
  | origin
  /-- Projected diagnostic. -/
  | error
  /-- Return from the slot bound check. -/
  | check
deriving DecidableEq

/-- Only explicit annotations and signatures enter erasure. -/
def spell : Kind → Surface.Ty
  | .bool => .named "bool"
  | .byte => .named "u8"
  | .word => .named "u32"
  | .size => .named "u64"
  | .hop => .named "BirProj"
  | .hops => .app "Vec" (.named "BirProj")
  | .place => .named "BirPlace"
  | .fn => .named "BirFunction"
  | .qualified => .named "compiler.BirFunction"
  | .slots => .app "Vec" (.named "BirSlot")
  | .slot => .named "BirSlot"
  | .metadata => .named "OwnMemo"
  | .flags => .app "Vec" (.named "u8")
  | .places => .named "OwnPlaces"
  | .tags => .app "buf" (.named "OwnOpTag")
  | .tag => .named "OwnOpTag"
  | .inst => .named "compiler.BirInst"
  | .op => .named "compiler.BirOp"
  | .rule => .named "OwnRule"
  | .origin => .app "Option" (.named "u32")
  | .error => .named "OwnInvalid"
  | .check => .unit

/-- The function and its slots are both projected to the slot types.
The instruction retains just its opcode and the StorePlace destination. -/
abbrev Value : Kind → Type
  | .bool => Bool
  | .byte => UInt8
  | .word | .slot => UInt32
  | .size => Nat
  | .hop => Bir
  | .hops => List Bir
  | .place => Place
  | .fn | .qualified | .slots => List UInt32
  | .metadata | .flags => List UInt8
  | .places | .tags => List Tag
  | .tag => Tag
  | .inst | .op => Op
  | .rule => Rule
  | .origin => Unit
  | .error => Fault
  | .check => Result

/-- Lexical bindings. -/
abbrev Scope := List (String × Kind)

/-- Literal values in the six excerpts. -/
inductive Const : Kind → Type where
  /-- Unsuffixed zero. -/
  | zero : Const .size
  /-- Unsuffixed one. -/
  | one : Const .size
  /-- Suffixed byte. -/
  | byte (n : UInt8) : Const .byte
  /-- An OwnRule enumerator. -/
  | rule (r : Rule) : Const .rule

/-- Typed field reads and integer methods. -/
inductive Unary : Kind → Kind → Type where
  /-- The projections on a place. -/
  | steps : Unary .place .hops
  /-- Root slot number. -/
  | root : Unary .place .word
  /-- Number of projections. -/
  | length : Unary .hops .size
  /-- Length of the flag table. -/
  | count : Unary .flags .size
  /-- Addressing conversion. -/
  | widen : Unary .word .size
  /-- Error position conversion. -/
  | narrow : Unary .size .word
  /-- Slot table. -/
  | slots : Unary .fn .slots
  /-- Stored type id. -/
  | ty : Unary .slot .word
  /-- Linear_types in the verifier. -/
  | flags : Unary .metadata .flags
  /-- Precomputed op_tag table. -/
  | tags : Unary .places .tags
  /-- Opcode of inst_cur. -/
  | op : Unary .inst .op

/-- Primitive binary operations and the qualified place type call. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Equality of byte values. -/
  | same : Binary .byte .byte .bool
  /-- Equality of sizes. -/
  | eq : Binary .size .size .bool
  /-- Type entry is available. -/
  | lt : Binary .size .size .bool
  /-- Root is beyond the slot table. -/
  | ge : Binary .size .size .bool
  /-- Predecessor only on the nonempty path. -/
  | sub : Binary .size .size .size
  /-- Read a slot. -/
  | slot : Binary .slots .size .slot
  /-- Read a projection. -/
  | hop : Binary .hops .size .hop
  /-- Read the linearity byte. -/
  | flag : Binary .flags .size .byte
  /-- Read a precomputed op tag. -/
  | tag : Binary .tags .size .tag
  /-- Call compiler.place_ty from the verifier. -/
  | placeTy : Binary .qualified .place .word

/-- Sole vector traversed with any. -/
inductive Collection : Kind → Kind → Type where
  /-- Projections in order. -/
  | hops : Collection .hop .hops

/-- The exact variables supplied by each successful match. -/
inductive Pattern : Kind → Scope → Type where
  /-- All three field projections carry field_ty. -/
  | field : Pattern .hop [("field_ty", .word)]
  /-- Index and deref both carry elem_ty. -/
  | elem : Pattern .hop [("elem_ty", .word)]
  /-- No bindings from this tag test. -/
  | projected : Pattern .tag []
  /-- The destination is in scope for the last conjunct and body. -/
  | store : Pattern .op [("place", .place)]
  /-- The test ignores bounds and register. -/
  | index : Pattern .hop []

/-- Arguments shared by call signatures and function bodies. -/
abbrev projArgs : Scope := [("hop", .hop)]
/-- Local signature in the compiler namespace. -/
abbrev placeArgs : Scope := [("f", .fn), ("place", .place)]
/-- Linearity lookup. -/
abbrev kindArgs : Scope := [("lin", .flags), ("ty", .word)]
/-- Origin lookup arguments. -/
abbrev originArgs : Scope := [("f", .qualified), ("bi", .word), ("ii", .word)]
/-- Error constructor helper. -/
abbrev failArgs : Scope := originArgs ++ [("rule", .rule)]
/-- Bound test before looking up the destination. -/
abbrev boundArgs : Scope :=
  [("f", .qualified), ("bi", .size), ("ii", .size), ("slot", .word), ("ns", .size)]
/-- Inputs in scope at the guard. -/
abbrev guardArgs : Scope :=
  [("f", .qualified), ("bi", .size), ("ii", .size), ("ns", .size),
   ("pl", .places), ("k", .size), ("inst_cur", .inst), ("om", .metadata)]

/-- Calls and the diagnostic record. -/
inductive Call : Scope → Kind → Type where
  /-- Projection type. -/
  | proj : Call projArgs .word
  /-- Classify destination. -/
  | linear : Call kindArgs .byte
  /-- Origin projection. -/
  | origin : Call originArgs .origin
  /-- OwnInvalid record. -/
  | make : Call [("block", .word), ("inst", .word), ("rule", .rule), ("origin", .origin)] .error
  /-- Produce the failure. -/
  | fail : Call failArgs .error
  /-- Check root. -/
  | bound : Call boundArgs .check

end Blood.Compiler.BIR.Stores.Program
