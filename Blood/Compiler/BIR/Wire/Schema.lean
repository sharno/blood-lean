import Blood.Compiler.BIR.Wire.Vectors

namespace Blood.Compiler.BIR.Wire
open Codec

/-- The table of an ordinal is part of its type. -/
inductive Table where
  /-- A function-local register. -/
  | reg
  /-- A local, temporary slot or formal. -/
  | slot
  /-- A row in the module type table. -/
  | type
  /-- A symbol or layout reference. -/
  | reference
  /-- A block of the current function. -/
  | block
  /-- An ownership loan. -/
  | loan
  /-- A source operation ordinal. -/
  | origin
  /-- A presentation local used by the debugger, distinct from a BIR slot. -/
  | presLocal
deriving Repr, DecidableEq

/-- No out-of-range u32 can be turned into an identifier. -/
structure Id (table : Table) where
  /-- The wire value, before looking it up in the proper table. -/
  number : Fin (2^32)
deriving Repr, DecidableEq

/-- Ordinals in the wire grammar are narrowed exactly once. -/
def idOf (table : Table) : Codec (Id table) :=
  (bounded (2^32)).record Id.mk Id.number

/-- The logical position in the unique referenced table. -/
def Id.index {k : Table} (i : Id k) : Nat := i.number.val

/-- Positional concatenation of two fields. -/
scoped infixr:52 " ⊗ " => Codec.pair

/-- Every consecutive zero-based enum used here fits into one octet.
The inverse check rejects any gaps or duplicate encodings. -/
def enumeration {α : Type} [DecidableEq α] (rows : List α) : Codec α :=
  byte.refineAs (fun b => rows[b.toNat]?) (fun a => UInt8.ofNat (rows.idxOf a))

/-- Four words used as an opaque linked identity. The decoder makes
no assumption about uniqueness of symbol or layout hashes. -/
structure Digest where
  /-- First word. -/
  a : Word
  /-- Second word. -/
  b : Word
  /-- Third word. -/
  c : Word
  /-- Fourth word. -/
  d : Word
deriving Repr, DecidableEq

/-- Positional encoding of the four digest words. -/
def digest : Codec Digest :=
  (word ⊗ word ⊗ word ⊗ word).record
    (fun (a, b, c, d) => ⟨a, b, c, d⟩) (fun x => (x.a, x.b, x.c, x.d))

/-- A module reference carries a role as well as its bytes. -/
inductive Reference where
  /-- Linked function. -/
  | callee (symbol : Digest)
  /-- Nominal layout. -/
  | layout (layout : Digest)
  /-- Function lifted out of a parent. -/
  | closure (parent : Digest) (ordinal : Fin (2^32))
  /-- A quoted definition. -/
  | lineage (hi lo : Word)
deriving Repr, DecidableEq

/-- Raw unsigned 32-bit quantities that are not table indices. -/
def small := bounded (2^32)

/-- Encoding of all four reference roles. -/
def reference : Codec Reference :=
  tagged (fun
    | .callee hash => 0 :: digest.pack hash
    | .layout hash => 1 :: digest.pack hash
    | .closure hash n => 2 :: (digest ⊗ small).pack (hash, n)
    | .lineage hi lo => 3 :: (word ⊗ word).pack (hi, lo)) fun
    | 0 => arm digest .callee
    | 1 => arm digest .layout
    | 2 => arm (digest ⊗ small) (fun (hash, n) => .closure hash n)
    | 3 => arm (word ⊗ word) (fun (hi, lo) => .lineage hi lo)
    | _ => reject

/-- The scalar wire formats in declaration order. -/
inductive ScalarKind where
  /-- Unsigned 8-bit. -/
  | u8
  /-- Unsigned 16-bit. -/
  | u16
  /-- Unsigned 32-bit. -/
  | u32
  /-- Unsigned 64-bit. -/
  | u64
  /-- Signed 8-bit. -/
  | i8
  /-- Signed 16-bit. -/
  | i16
  /-- Signed 32-bit. -/
  | i32
  /-- Signed 64-bit. -/
  | i64
  /-- Single precision. -/
  | f32
  /-- Double precision. -/
  | f64
  /-- Half precision. -/
  | f16
deriving Repr, DecidableEq

/-- Scalar spelling. Semantic checks further restrict executable operations. -/
def scalar : Codec ScalarKind :=
  enumeration [.u8, .u16, .u32, .u64, .i8, .i16, .i32, .i64, .f32, .f64, .f16]

/-- The value and place types presently admitted by this reader. -/
inductive Node where
  /-- No payload. -/
  | unit
  /-- Boolean flag. -/
  | bool
  /-- Numeric scalar. -/
  | scalar (format : ScalarKind)
  /-- Named record. -/
  | record (ref : Id .reference)
  /-- Named sum. -/
  | sum (ref : Id .reference)
  /-- Positional aggregate. -/
  | tuple (items : List (Id .type))
  /-- Fixed array. -/
  | array (elem : Id .type) (len : Fin (2^32))
  /-- Borrowed sequence. -/
  | slice (elem : Id .type)
  /-- String. -/
  | text
  /-- Buffer. -/
  | buffer (elem : Id .type)
  /-- Shared handle. -/
  | view (elem : Id .type)
  /-- Mutable handle. -/
  | mutable (elem : Id .type)
deriving Repr, DecidableEq

/-- Keep the upstream discriminants, including gaps for unsupported types. -/
def node : Codec Node :=
  tagged (fun
    | .unit => [0]
    | .bool => [1]
    | .scalar kind => 2 :: scalar.pack kind
    | .record ref => 3 :: (idOf .reference).pack ref
    | .sum ref => 4 :: (idOf .reference).pack ref
    | .tuple items => 5 :: (idOf .type).vector.pack items
    | .array elem n => 6 :: (idOf .type ⊗ small).pack (elem, n)
    | .slice elem => 7 :: (idOf .type).pack elem
    | .text => [8]
    | .buffer elem => 9 :: (idOf .type).pack elem
    | .view elem => 13 :: (idOf .type).pack elem
    | .mutable elem => 14 :: (idOf .type).pack elem) fun
    | 0 => constant .unit
    | 1 => constant .bool
    | 2 => arm scalar .scalar
    | 3 => arm (idOf .reference) .record
    | 4 => arm (idOf .reference) .sum
    | 5 => arm (idOf .type).vector .tuple
    | 6 => arm (idOf .type ⊗ small) (fun (t, n) => .array t n)
    | 7 => arm (idOf .type) .slice
    | 8 => constant .text
    | 9 => arm (idOf .type) .buffer
    | 13 => arm (idOf .type) .view
    | 14 => arm (idOf .type) .mutable
    | _ => reject

end Blood.Compiler.BIR.Wire
