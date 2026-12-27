import Tests.Kernel.Rounding
import Blood.Prove.Numeric.Guard

namespace Blood.Prove.Numeric.Kernel.Signed
open Blood.Surface.Tests Witness

set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

/-- Toggle the sign bit to make unsigned ordering agree with signed ordering. -/
def bias : Procedure := ⟨⟨"bias_i64", [("x", .sint)], .uint⟩, fun f => some (biasInt f.1)⟩

/-- Convert ordered endpoints back to signed words. -/
def unbias : Procedure := ⟨⟨"unbias_i64", [("x", .uint)], .sint⟩, fun f => some (unbiasInt f.1)⟩

theorem bias_link : link [] (excerpt kernel 371 371) = some [bias] := by
  apply link_eq
  rw [read, read_range 371 371 (by decide)]
  kernel_rfl

theorem unbias_link : link [] (excerpt kernel 374 374) = some [unbias] := by
  apply link_eq
  rw [read, read_range 374 374 (by decide)]
  kernel_rfl

private def inputs : Context := [("off_b", .sint), ("off_a", .sint), ("bound", .bound)]

/-- Keep the 65-bit result until the consumer chooses how to narrow it. -/
def delta : Procedure :=
  ⟨⟨"exact_delta", inputs, .delta⟩, fun f => some (exactDelta f.1 f.2.1 f.2.2.1)⟩

private def deltaBody (b a : Int64) (strict : Bool) : Option ExactDelta :=
  if decide (b ≥ a) then
    let d := b.toUInt64 - a.toUInt64
    if !strict then some (.nonNeg d)
    else if decide (d > 0) then (subtract d 1).bind fun v => some (.nonNeg v)
    else some (.neg 1)
  else
    let m := a.toUInt64 - b.toUInt64
    if !strict then some (.neg m)
    else if decide (m < UInt64.ofNat (2^64 - 1)) then
      (narrow (m.toNat + (1 : UInt64).toNat)).bind fun v => some (.neg v)
    else some .belowMin

theorem delta_link : link [] (excerpt kernel 385 398) = some [delta] := by
  refine install (fun f => deltaBody f.1 f.2.1 (decide (f.2.2.1 = .strict))) ?_ ?_
  · rw [read, read_range 385 398 (by decide)]
    refine function_eq (by decide +kernel) ?_
    rintro ⟨b, a, k, _⟩
    cases k <;> kernel_rfl
  · rintro ⟨b, a, k, _⟩
    simp only [delta, deltaBody, exactDelta, decide_eq_true_eq]
    split
    · split
      · rfl
      · split
        · rename_i pos
          have le : (1 : UInt64) ≤ b.toUInt64 - a.toUInt64 := by
            rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]
            rwa [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero] at pos
          rw [subtract_ok le]
          rfl
        · rfl
    · split
      · rfl
      · split
        · rename_i lt
          have top : (UInt64.ofNat (2^64 - 1)).toNat = 2^64 - 1 := by decide
          rw [UInt64.lt_iff_toNat_lt, top] at lt
          rw [narrow, UInt64.toNat_one, ite_eq_left (by omega), Option.bind_some]
          rfl
        · rfl

/-- The graph constructor depends only on the exact difference. -/
def edge : Procedure :=
  ⟨⟨"edge_weight", inputs, .maybe .sint⟩, fun f => some (edgeWeight f.1 f.2.1 f.2.2.1)⟩

private def weightBody : ExactDelta → Option (Option Int64)
  | .nonNeg k => if decide (k ≤ Int64.maxValue.toUInt64) then some (some k.toInt64) else some none
  | .neg m => if decide (m ≤ unsignedAbs Int64.minValue) then some (some (-m).toInt64) else some none
  | .belowMin => some none

-- Isolate the current delta from the enclosing calculation so the parsed
-- match can be checked once per constructor, independently of its producer.
private def readWeight (d : ExactDelta) : Option (Option Int64) := do
  let fixed : Procedure := ⟨delta.header, fun _ => some d⟩
  let fn ← (cached 402 408).bind (elaborate [fixed])
  if same : fn.header = edge.header then
    let body : edge.header.Body := same ▸ fn.body
    body (0, 0, .strict, ())
  else none

private theorem readWeight_eq (d : ExactDelta) : readWeight d = weightBody d := by
  cases d <;> kernel_rfl

/-- Signed arithmetic followed by the exact difference. -/
def dependencies := delta :: ceil :: floor :: mul :: basic

theorem edge_link : link dependencies (excerpt kernel 402 408) = some (edge :: dependencies) := by
  refine install (fun f => weightBody (exactDelta f.1 f.2.1 f.2.2.1)) ?_ ?_
  · rw [read, read_range 402 408 (by decide)]
    refine function_eq (by decide +kernel) ?_
    rintro ⟨b, a, k, _⟩
    rw [← readWeight_eq]
    kernel_rfl
  · rintro ⟨b, a, k, _⟩
    simp only [edge, edgeWeight]
    cases exactDelta b a k <;> simp only [weightBody, ExactDelta.weight, decide_eq_true_eq]
    all_goals first | rfl | split <;> rfl

/-- All the signed declarations in this group, in original file order.
The edge constructor is later in the file. -/
def declarations :=
  [excerpt kernel 185 185, excerpt kernel 186 186, excerpt kernel 187 187,
   excerpt kernel 188 188, excerpt kernel 191 199, excerpt kernel 202 207,
   excerpt kernel 210 215, excerpt kernel 385 398, excerpt kernel 402 408]

/-- Equality of executable libraries. Every call resolves to the earlier
source implementation. The result covers every input, including overflow,
invalid divisors and failure to form an edge. -/
theorem exact_library : build declarations = some (edge :: dependencies) := by
  simp only [build, declarations, List.foldlM_cons, List.foldlM_nil, sat_link, wraps_link,
    add_link, sub_link, Option.bind_eq_bind, Option.bind_some]
  change (link basic (excerpt kernel 191 199)).bind _ = _
  simp only [mul_link, floor_link, ceil_link, Option.bind_some]
  rw [relink (other := ceil :: floor :: mul :: basic) delta_link (read_range 385 398 (by decide)) rfl, Option.bind_some]
  exact edge_link

end Blood.Prove.Numeric.Kernel.Signed
