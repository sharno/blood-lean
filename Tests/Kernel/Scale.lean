import Tests.Kernel.Join
import Blood.Prove.Stamped.Scale

namespace Blood.Prove.Numeric.Kernel.Tagged
open Blood.Surface.Tests Stamped

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

private def guardedProducts (w : UInt8) (lo hi : Option Int64) : Option (Option Span) :=
  let pair : Option (Int64 × Int64 × Unit) := do
    let left ← lo.map (fun a => (a, ()))
    let right ← hi.map (fun b => (b, ()))
    return (left.1, right)
  let first := pair.bind fun p =>
    let l := p.1
    let h := p.2.1
    let test :=
      if decide (l ≥ Int64.ofInt (lowerI w)) then some (decide (h ≤ Int64.ofInt (upperI w)))
      else some false
    match test with
    | some true => some (some (some (Span.signed w l h)))
    | some false => none
    | none => some none
  ([first, some (some none)].findSome? id).join

private def unsignedProduct (w : UInt8) (l h : UInt64) (scale : Int64) :=
  let factor := scale.toUInt64
  ((divide (UInt64.ofNat (upperU w)) factor).bind fun bound =>
    some (decide (h > bound))).bind fun reject =>
      if reject then some none
      else (buildTriple Span.unsigned (some w)
        (narrow (l.toNat * factor.toNat)) (narrow (h.toNat * factor.toNat))).bind fun product =>
          some (some product)

private def scaleBody (s : Span) (scale : Int64) :=
  if decide (scale < 1) then some none
  else if decide (scale = 1) then some (some s)
  else match s with
    | .unsigned w l h => unsignedProduct w l h scale
    | .signed w l h => guardedProducts w (checkedMul l scale) (checkedMul h scale)
    | .float32 .. | .float64 .. => some none

/-- A checked scale is total on valid spans. -/
def scale : Procedure :=
  ⟨⟨"scale_span_exact", [("s", .tagged), ("scale", .sint)], .maybe .tagged⟩,
    fun f => scaleExact f.1 f.2.1⟩

private def dependencies := [Signed.mul, Widths.unsigned, Widths.minimum, Widths.maximum]

private theorem parsed :
    read dependencies scale.header (excerpt kernel 280 299) =
      some (fun f => scaleBody f.1 f.2.1) := by
  rw [read, read_range 280 299 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨s, k, _⟩
  cases s <;> kernel_rfl

private theorem signed_eval (w : UInt8) (lo hi : Option Int64) :
    guardedProducts w lo hi = some (signedPair w lo hi) := by
  cases lo <;> cases hi <;> try rfl
  rename_i a b
  simp only [guardedProducts, signedPair, Option.map_some, Option.bind_eq_bind, Option.bind_some,
    pure, ge_iff_le, Int64.le_iff_toInt_le, lowerI_exact, upperI_exact]
  by_cases low : lowerI w ≤ a.toInt <;> by_cases high : b.toInt ≤ upperI w <;>
    simp [low, high, List.findSome?]

private theorem unsigned_eval (w : UInt8) (l h : UInt64) (k : Int64) (pos : 1 ≤ k.toInt) :
    unsignedProduct w l h k = scaleU w l h k.toInt.toNat := by
  have conv := positive_repr (x := k) (by omega)
  have nz : k.toUInt64 ≠ 0 := by
    rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]
    omega
  simp only [unsignedProduct, divide, ite_eq_right nz, Option.bind_some, decide_eq_true_eq,
    gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, upperU_exact, conv, scaleU]
  have cmp := Nat.le_div_iff_mul_le (x := h.toNat) (y := upperU w)
    (show 0 < k.toInt.toNat by omega)
  split
  · rw [ite_eq_right (by omega)]
    rfl
  · rw [ite_eq_left (by omega)]
    cases narrow (l.toNat * k.toInt.toNat) <;> cases narrow (h.toNat * k.toInt.toNat) <;> rfl

private theorem scale_eval_source (s : Span) (k : Int64) : scaleBody s k = scaleExact s k := by
  simp only [scaleBody, scaleExact, decide_eq_true_eq]
  split
  · rfl
  · rename_i positive
    split
    · rfl
    · cases s with
      | unsigned =>
        rw [Int64.lt_iff_toInt_lt, Int64.toInt_one] at positive
        exact unsigned_eval _ _ _ _ (Int.le_of_not_gt positive)
      | signed => exact signed_eval ..
      | float32 | float64 => rfl

theorem scale_link : link dependencies (excerpt kernel 280 299) =
    some (scale :: dependencies) := by
  apply link_eq
  erw [parsed]
  exact congrArg some (funext fun _ => scale_eval_source ..)

end Blood.Prove.Numeric.Kernel.Tagged
