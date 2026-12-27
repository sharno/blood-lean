import Blood.Prove.Witness.Delta

namespace Blood.Prove.Numeric

/-- An ordered comparison returns both updates, or rejects the conjunction. -/
inductive OrderedTighten where
  /-- No pair satisfies the comparison. -/
  | conflict
  /-- Upper bound of the left operand and lower bound of the right operand. -/
  | bounds (newHigh newLow : Option UInt64)
deriving Repr, DecidableEq

/-- Exact classification of a product after subtraction, before conversion. -/
inductive MulSub where
  /-- The mathematical answer is negative. -/
  | belowZero
  /-- The answer belongs to the requested range. -/
  | inRange (v : UInt64)
  /-- The answer is above its upper bound. -/
  | aboveMax
deriving Repr, DecidableEq

/-- The two words returned by the unsigned widening multiply primitive. -/
structure WideProduct where
  /-- Low word. -/
  lo : UInt64
  /-- High word. -/
  hi : UInt64
deriving Repr, DecidableEq

/-- Split the exact product into ordered limbs without wrapping the input. -/
def mulWide (x y : UInt64) : WideProduct :=
  let p := x.toNat * y.toNat
  ⟨UInt64.ofNat p, UInt64.ofNat (p / 2^64)⟩

/-- Mask used to translate the signed order into the unsigned order. -/
def signMask : UInt64 := (1 : UInt64) <<< (63 : UInt64)

/-- Translate a signed endpoint to its position in unsigned order. -/
def biasInt (x : Int64) : UInt64 := x.toUInt64 ^^^ signMask

/-- Undo the sign-bit permutation on an ordered endpoint. -/
def unbiasInt (x : UInt64) : Int64 := (x ^^^ signMask).toInt64

end Blood.Prove.Numeric
