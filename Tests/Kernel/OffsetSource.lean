import Tests.Kernel.ClampOps

namespace Blood.Prove.Numeric.Kernel.Clamps
open Blood.Surface.Tests Stamped Witness

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

/-- One normal path writes each side, then packages both changes. -/
def highCodeI (w : UInt8) (l h y : Int64) (step : Option Int64) (next : Resume) :=
  whenSome step (fun off =>
    matchWord (checkedAdd y off) (fun z =>
      let bad := if decide (z < Int64.ofInt (lowerI w)) then some true else some (decide (z < l))
      bad.bind fun conflict =>
        if conflict then some .conflict else
          let valid := if decide (z ≤ Int64.ofInt (upperI w)) then some (decide (z < h))
            else some false
          valid.bind fun write =>
            if write then next (some (.signed w l z)) else next none)
    (if decide (off < 0) then some .conflict else next none)) (next none)

/-- Reverse signed comparison. -/
def lowCodeI (w : UInt8) (l h x : Int64) (step : Option Int64) (next : Resume) :=
  whenSome step (fun off =>
    matchWord (checkedAdd x off) (fun z =>
      let bad := if decide (z > Int64.ofInt (upperI w)) then some true else some (decide (z > h))
      bad.bind fun conflict =>
        if conflict then some .conflict else
          let valid := if decide (z ≥ Int64.ofInt (lowerI w)) then some (decide (z > l))
            else some false
          valid.bind fun write =>
            if write then next (some (.signed w z h)) else next none)
    (if decide (off > 0) then some .conflict else next none)) (next none)

/-- A negative offset tests the unsigned subtrahend before forming a difference. -/
def highCodeU (w : UInt8) (l h y : UInt64) (step : Option Int64) (next : Resume) :=
  whenSome step (fun off =>
    if decide (off < 0) then
      (magnitude off).bind fun mag =>
        if decide (y < mag) then some .conflict
        else (subtract y mag).bind fun z => highWord w l h z next
    else
      let k := off.toUInt64
      (sumFits y k (UInt64.ofNat (upperU w))).bind fun fits =>
        if fits then (narrow (y.toNat + k.toNat)).bind fun z => highWord w l h z next
        else next none) (next none)

/-- The zero step avoids the failing complement-plus-one expression at zero. -/
def lowCodeU (w : UInt8) (l h x : UInt64) (step : Option Int64) (next : Resume) :=
  whenSome step (fun off =>
    if decide (off > 0) then
      let k := off.toUInt64
      (sumTooBig x k (UInt64.ofNat (upperU w))).bind fun bad =>
        if bad then some .conflict else
          (narrow (x.toNat + k.toNat)).bind fun z => lowWord w l h z next
    else
      let finish := fun mag =>
        if decide (x ≥ mag) then (subtract x mag).bind fun z => lowWord w l h z next
        else next none
      if decide (off = 0) then finish 0 else (magnitude off).bind finish) (next none)

/-- The outer match separates sign families but permits different widths. -/
def compareBody (s : Span) (a : Int64) (t : Span) (b : Int64) (bound : Bound) :=
  let up := edgeWeight b a bound
  match s, t with
  | .unsigned u l h, .unsigned v p q =>
    highCodeU u l h q up fun left =>
      stepB a b bound fun down => lowCodeU v p q l down fun right => some (changes left right)
  | .signed u l h, .signed v p q =>
    highCodeI u l h q up fun left =>
      stepB a b bound fun down => lowCodeI v p q l down fun right => some (changes left right)
  | _, _ => some .same

/-- Relational clamp with both offsets in the header. -/
def offsets : Procedure :=
  ⟨⟨"tighten_spans", [("ra", .tagged), ("ao", .sint), ("rb", .tagged), ("bo", .sint),
      ("bound", .bound)], .tightening⟩, fun f =>
    some (refineOffsets f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1)⟩

theorem parsed_offsets : Control.read Products.library offsets.header (excerpt kernel 395 475) =
    some (fun f => compareBody f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1) := by
  rw [Control.read, read_update 395 475 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨s, a, t, b, kind, _⟩
  cases s <;> cases t
  case unsigned.unsigned => cases kind <;> kernel_rfl
  case signed.signed => cases kind <;> kernel_rfl
  all_goals kernel_rfl

end Blood.Prove.Numeric.Kernel.Clamps
