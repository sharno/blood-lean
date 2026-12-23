import Tests.Kernel.ScaleReverse
import Blood.Prove.Stamped.ScaleUnsigned

namespace Blood.Prove.Numeric.Kernel.Scales
open Blood.Surface.Tests Stamped Witness Clamps

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

/-- Check the product against the machine width, independently of the
narrower stamped width. -/
def mulGuard (x d : UInt64) : Option Bool :=
  (divide (UInt64.ofNat Interval.ceiling) d).bind (fun cap => some (decide (x ≤ cap)))

/-- In the negative-offset arm the subtraction precedes division.
The other arm uses the carries of two separately divided words. -/
def reachUCode (w : UInt8) (l h q d : UInt64) (c : Int64) (next : Resume) : Answer :=
  if decide (c < 0) then
    (magnitude c).bind fun mag =>
      if decide (q < mag) then some .conflict else
        ((subtract q mag).bind (divide · d)).bind fun z => highWord w l h z next
  else
    let y := c.toUInt64
    let quot := quotientSum q y d
    let carry := (residualSum q y d).bind (divide · d)
    let reach := quot.bind (fun a => carry.bind (fun b => narrow (a.toNat + b.toNat)))
    reach.bind fun z => highWord w l h z next

/-- Start the floor calculation with an already checked product. -/
def floorFrom (v : UInt8) (p q prod : UInt64) (c : Int64) (next : Resume) : Answer :=
  let cap := UInt64.ofNat (upperU v)
  if decide (c ≤ 0) then
    let finish := fun mag =>
      (sumTooBig prod mag cap).bind fun bad =>
        if bad then some .conflict else
          (narrow (prod.toNat + mag.toNat)).bind fun z => lowWord v p q z next
    if decide (c = 0) then finish 0 else (magnitude c).bind finish
  else
    let y := c.toUInt64
    if decide (prod > y) then (subtract prod y).bind fun z => lowWord v p q z next
    else lowWord v p q 0 next

/-- The overflow arm reports a contradiction only for nonpositive c. -/
def floorUCode (v : UInt8) (p q l d : UInt64) (c : Int64) (next : Resume) : Answer :=
  (mulGuard l d).bind fun safe =>
    if safe then
      (narrow (l.toNat * d.toNat)).bind fun prod => floorFrom v p q prod c next
    else if decide (c ≤ 0) then some .conflict else next none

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

theorem parsed_unsigned : Control.read signedLib unsignedForward.header (excerpt kernel 479 518) =
    some (fun f => frontU f.1 f.2.1 f.2.2.1 f.2.2.2.1) := by
  rw [Control.read, read_update 479 518 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨s, k, t, c, _⟩
  cases s <;> cases t <;> kernel_rfl

/-- Evaluate the right upper bound only after the product guard. -/
def capFrom (w v : UInt8) (p q prod : UInt64) (c : Int64) (next : Resume) : Answer :=
  if decide (c < 0) then
    (magnitude c).bind fun mag =>
      if decide (prod < mag) then some .conflict else
        (subtract prod mag).bind fun z => highWord v p q z next
  else
    let k := c.toUInt64
    (sumFits prod k (UInt64.ofNat (upperU w))).bind fun fits =>
      if fits then
        (narrow (prod.toNat + k.toNat)).bind fun z => highWord v p q z next
      else next none

/-- A product beyond the word width skips the upper update. -/
def capUCode (w v : UInt8) (p q h d : UInt64) (c : Int64) (next : Resume) : Answer :=
  (mulGuard h d).bind fun safe =>
    if safe then
      (narrow (h.toNat * d.toNat)).bind fun prod => capFrom w v p q prod c next
    else next none

/-- The ceiling correction is itself an expression inside the final sum. -/
def roundExtra (rem d : UInt64) : Option UInt64 :=
  if decide (rem > 0) then
    ((subtract rem 1).bind (divide · d)).bind fun z => narrow (z.toNat + 1)
  else some 0

/-- Form a ceiling on a sum or a positive difference. -/
def needUCode (u : UInt8) (l h p d : UInt64) (c : Int64) (next : Resume) : Answer :=
  if decide (c < 0) then
    (magnitude c).bind fun mag =>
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
    unsignedReverse.header (excerpt kernel 558 599) =
    some (fun f => backU f.1 f.2.1 f.2.2.1 f.2.2.2.1) := by
  rw [Control.read, read_update 558 599 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨s, k, t, c, _⟩
  cases s <;> cases t <;> kernel_rfl

end Blood.Prove.Numeric.Kernel.Scales
