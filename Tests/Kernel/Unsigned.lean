import Tests.Kernel.Install
import Blood.Prove.Numeric.Words

namespace Blood.Prove.Numeric.Kernel.Unsigned
open Blood.Surface.Tests Interval

set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

/-- The complement of a comparison for the opposite control-flow edge. -/
def flip : Procedure :=
  ⟨⟨"cmp_flip", [("op", .comparison)], .comparison⟩, fun f => some f.1.flip⟩

private def pair := [("a", Kind.uint), ("b", Kind.uint)]

/-- Saturating unsigned addition. -/
def satAdd : Procedure :=
  ⟨⟨"sat_add_u", pair, .uint⟩, fun f => some (satAddU f.1 f.2.1)⟩

/-- Saturating unsigned subtraction. -/
def satSub : Procedure :=
  ⟨⟨"sat_sub_u", pair, .uint⟩, fun f => some (satSubU f.1 f.2.1)⟩

theorem flip_link : link [] (excerpt kernel 72 78) = some [flip] := by
  apply link_eq
  rw [read, read_range 72 78 (by decide)]
  change some _ = _
  apply congrArg some
  funext ⟨op, _⟩
  cases op <;> rfl

theorem satAdd_link : link [flip] (excerpt kernel 87 87) = some [satAdd, flip] := by
  refine install (fun f =>
    let x := f.1
    let y := f.2.1
    if decide (x + y < x) then some (UInt64.ofNat ceiling) else some (x+y)) (by rw [read, read_range 87 87 (by decide)]; rfl) ?_
  intro f
  simp only [satAdd, satAddU, decide_eq_true_eq]
  split <;> rfl

theorem satSub_link : link [satAdd, flip] (excerpt kernel 88 88) =
    some [satSub, satAdd, flip] := by
  refine install (fun f =>
    let x := f.1
    let y := f.2.1
    if decide (x < y) then some (0 : UInt64) else if x < y then none else some (x-y))
    (by rw [read, read_range 88 88 (by decide)]; rfl) ?_
  intro f
  simp only [satSub, satSubU, decide_eq_true_eq]
  split <;> simp_all

/-- Base library required by interval arithmetic. -/
def scalar := [satSub, satAdd, flip]

end Blood.Prove.Numeric.Kernel.Unsigned
