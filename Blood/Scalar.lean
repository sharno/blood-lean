/-! Common function interfaces for the unsigned scalar source and target.
No operator semantics or control flow is shared. -/
namespace Blood.Scalar

/-- The exact argument conventions of this projection. -/
inductive ABI where
  /-- One i64. -/
  | unary
  /-- Two i64s. -/
  | binary
  /-- A readonly slice and a word index. -/
  | slice
deriving DecidableEq

/-- The machine width of every word in this subset. -/
abbrev U64 := Fin (2^64)

/-- The caller supplies a live, contiguous, readonly allocation of aligned
words. Its byte length fits an LLVM signed 64-bit pointer offset. -/
structure Slice where
  /-- Logical word count. -/
  size : Nat
  /-- Room for pointer arithmetic including the one-past address. -/
  extent : size * 8 < 2^63
  /-- Only elements with an actual bound are readable. -/
  read : Fin size → U64

/-- Arguments indexed by the signature of the target definition. -/
def Inputs : ABI → Type
  | .unary => U64
  | .binary => U64 × U64
  | .slice => Slice × U64

end Blood.Scalar
