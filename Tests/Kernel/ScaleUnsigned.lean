import Tests.Kernel.ScaleReverse
import Blood.Prove.Stamped.ScaleUnsigned

namespace Blood.Prove.Numeric.Kernel.Scales
open Blood.Surface.Tests Stamped Witness Clamps

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

/-- In the negative-offset arm the subtraction precedes division.
The other arm uses the carries of two separately divided words. -/
def reachUCode (w : UInt8) (l h q d : UInt64) (c : Int64) (next : Resume) : Answer :=
  if decide (c < 0) then
    let mag := unsignedAbs c
    if decide (q < mag) then some .conflict else
        ((subtract q mag).bind (divide · d)).bind fun z => highWord w l h z next
  else
    let y := c.toUInt64
    let quot := quotientSum q y d
    let carry := (residualSum q y d).bind (divide · d)
    let reach := quot.bind (fun a => carry.bind (fun b => narrow (a.toNat + b.toNat)))
    reach.bind fun z => highWord w l h z next

/-- First clamp the product to the right operand's width. -/
def floorUCode (v : UInt8) (p q l d : UInt64) (c : Int64) (next : Resume) : Answer :=
  matchFloor (scaledFloor l d c (UInt64.ofNat (upperU v))) (fun z => lowWord v p q z next)

/-- Preserve both writes, unless an earlier local update leaves the function. -/
def frontU (s : Span) (k : Int64) (t : Span) (c : Int64) : Answer :=
  match s, t with
  | .unsigned u l h, .unsigned v p q =>
    if decide (k < 2) then some .same else
      reachUCode u l h q k.toUInt64 c fun a =>
        floorUCode v p q l k.toUInt64 c fun b => some (changes a b)
  | _, _ => some .same

/-- The forward unsigned solver. -/
def unsignedForward :=
  scaleProc "tighten_scaled_unsigned" (fun s k t c => some (forwardU s k t c))

theorem parsed_unsigned : Control.read signedLib unsignedForward.header (excerpt kernel 509 534) =
    some (fun f => frontU f.1 f.2.1 f.2.2.1 f.2.2.2.1) := by
  rw [Control.read, read_update 509 534 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨s, k, t, c, _⟩
  cases s <;> cases t <;> kernel_rfl

/-- The common width check precedes the upper bound calculation. -/
def capUCode (w v : UInt8) (p q h d : UInt64) (c : Int64) (next : Resume) : Answer :=
  matchTop (scaledTop h d c (UInt64.ofNat (upperU w))) (fun z => highWord v p q z next)
    (next none)

/-- The ceiling correction is itself an expression inside the final sum. -/
def roundExtra (rem d : UInt64) : Option UInt64 :=
  if decide (rem > 0) then
    ((subtract rem 1).bind (divide · d)).bind fun z => narrow (z.toNat + 1)
  else some 0

/-- Form a ceiling on a sum or a positive difference. -/
def needUCode (u : UInt8) (l h p d : UInt64) (c : Int64) (next : Resume) : Answer :=
  if decide (c < 0) then
    let mag := unsignedAbs c
    (residualSum p mag d).bind fun rem =>
        let need := (quotientSum p mag d).bind fun a =>
          (roundExtra rem d).bind fun b => narrow (a.toNat + b.toNat)
        need.bind fun z => lowWord u l h z next
  else
    let k := c.toUInt64
    if decide (p > k) then
      let n := (subtract p k).bind (subtract · 1)
      let need := (n.bind (divide · d)).bind fun a => narrow (a.toNat + 1)
      need.bind fun z => lowWord u l h z next
    else next none

/-- The reverse unsigned function writes the right operand first. -/
def backU (s : Span) (k : Int64) (t : Span) (c : Int64) : Answer :=
  match s, t with
  | .unsigned u l h, .unsigned v p q =>
    let early := more (some (decide (u ≠ v))) (decide (k < 2))
    early.bind fun skip =>
      if skip then some .same else
        capUCode u v p q h k.toUInt64 c fun b =>
          needUCode u l h p k.toUInt64 c fun a => some (changes a b)
  | _, _ => some .same

/-- The reverse unsigned solver. -/
def unsignedReverse :=
  scaleProc "tighten_le_scaled_unsigned" (fun s k t c => some (backwardU s k t c))

theorem parsed_unsigned_reverse : Control.read (unsignedForward :: signedLib)
    unsignedReverse.header (excerpt kernel 572 604) =
    some (fun f => backU f.1 f.2.1 f.2.2.1 f.2.2.2.1) := by
  rw [Control.read, read_update 572 604 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨s, k, t, c, _⟩
  cases s <;> cases t <;> kernel_rfl

end Blood.Prove.Numeric.Kernel.Scales
