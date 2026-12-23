/-! Machine values of the Span sum type in compiler/prove/kernel.blood.
The integer transfers can pass floating spans through unchanged. Their
endpoints are opaque bit patterns here, with a separate flag for NaN. -/
namespace Blood.Prove.Stamped

/-- Runtime representation of a span, including every stamp and payload. -/
inductive Span where
  /-- A closed interval of unsigned values at a given width. -/
  | unsigned (bits : UInt8) (lo hi : UInt64)
  /-- A closed interval of signed values at a given width. -/
  | signed (bits : UInt8) (lo hi : Int64)
  /-- Opaque endpoints of a single-precision interval. -/
  | float32 (lo hi : UInt32) (nan : Bool)
  /-- Opaque endpoints of a double-precision interval. -/
  | float64 (lo hi : UInt64) (nan : Bool)
deriving DecidableEq, Repr

/-- The sign family at an integer type. -/
inductive Sign where
  /-- The minimum is zero. -/
  | unsigned
  /-- Two's complement. -/
  | signed
deriving DecidableEq, Repr

/-- The width stamp distinguishes two ranges with identical endpoints. -/
structure Format where
  /-- Signed or unsigned. -/
  sign : Sign
  /-- Width carried by the verifier. -/
  bits : UInt8
deriving DecidableEq, Repr

/-- An integer range over unbounded mathematical values. -/
structure Range where
  /-- The format determining which values can be stored. -/
  fmt : Format
  /-- Inclusive lower endpoint. -/
  lo : Int
  /-- Inclusive upper endpoint. -/
  hi : Int
deriving DecidableEq, Repr

/-- Forget the physical representation. Floating ranges are never
silently coerced to integers. -/
def Span.decode : Span → Option Range
  | .unsigned w lo hi => some ⟨⟨.unsigned, w⟩, lo.toNat, hi.toNat⟩
  | .signed w lo hi => some ⟨⟨.signed, w⟩, lo.toInt, hi.toInt⟩
  | .float32 .. | .float64 .. => none

/-- The conversion must be justified by a bounds proof when used. -/
def Range.encode (r : Range) : Span :=
  match r.fmt.sign with
  | .unsigned => .unsigned r.fmt.bits (UInt64.ofNat r.lo.toNat) (UInt64.ofNat r.hi.toNat)
  | .signed => .signed r.fmt.bits (Int64.ofInt r.lo) (Int64.ofInt r.hi)

/-- Set membership, without assuming bounds or ordering. -/
def Range.Holds (r : Range) (x : Int) : Prop := r.lo ≤ x ∧ x ≤ r.hi

/-- The result of refining a single value by a disequality. -/
inductive NeResult where
  /-- No information representable by a strictly narrower range. -/
  | same
  /-- One endpoint can move inwards. -/
  | narrowed (span : Span)
  /-- No value survives. -/
  | conflict
deriving DecidableEq, Repr

/-- Refinement of a pair of ranges. An omitted side remains unchanged. -/
inductive TightenResult where
  /-- Keep both inputs. -/
  | same
  /-- Replace exactly the sides supplied. -/
  | narrowed (a b : Option Span)
  /-- The constraint contradicts the input facts. -/
  | conflict
deriving DecidableEq, Repr

/-- The three answers to an overflow query. -/
inductive Verdict where
  /-- Every admissible result is in range. -/
  | holds
  /-- Every admissible result is out of range. -/
  | breaks
  /-- Neither conclusion has been established. -/
  | unshown
deriving DecidableEq, Repr

end Blood.Prove.Stamped
