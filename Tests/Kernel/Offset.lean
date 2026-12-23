import Tests.Kernel.OffsetSource

namespace Blood.Prove.Numeric.Kernel.Clamps
open Blood.Surface.Tests Stamped Witness

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

theorem highCodeI_eq (w : UInt8) (l h y : Int64) (step : Option Int64) (next : Resume) :
    highCodeI w l h y step next = (upperStepI w l h y step).next next := by
  cases step with
  | none => rfl
  | some off =>
    simp only [highCodeI, whenSome, Option.map_some, matchWord_eq, and_then, or_else]
    rw [upperStepI]
    cases checkedAdd y off with
    | none =>
      simp only [Option.elim_none, decide_eq_true_eq]
      split <;> rfl
    | some z =>
      simp only [Option.elim_some, reachI, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, lowerI_exact, upperI_exact]
      split <;> first | rfl | split <;> rfl

theorem lowCodeI_eq (w : UInt8) (l h x : Int64) (step : Option Int64) (next : Resume) :
    lowCodeI w l h x step next = (lowerStepI w l h x step).next next := by
  cases step with
  | none => rfl
  | some off =>
    simp only [lowCodeI, whenSome, Option.map_some, matchWord_eq, and_then, or_else]
    rw [lowerStepI]
    cases checkedAdd x off with
    | none =>
      simp only [Option.elim_none, decide_eq_true_eq]
      split <;> rfl
    | some z =>
      simp only [Option.elim_some, floorI, Bool.and_eq_true, Bool.or_eq_true, gt_iff_lt, ge_iff_le,
        decide_eq_true_eq, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, lowerI_exact, upperI_exact]
      split <;> first | rfl | split <;> rfl

theorem highCodeU_eq (w : UInt8) (l h y : UInt64) (step : Option Int64) (next : Resume) :
    highCodeU w l h y step next = (upperStepU w l h y step).next next := by
  cases step with
  | none => rfl
  | some off =>
    simp only [highCodeU, whenSome, Option.map_some, upperStepU, decide_eq_true_eq,
      sumFits_eq, upperU_exact, Option.bind_some]
    split
    · rename_i negative
      rw [magnitude_exact (by simpa [Int64.lt_iff_toInt_lt] using negative), Option.bind_some]
      split
      · rfl
      · rename_i ok
        have le : 0 - off.toUInt64 ≤ y := UInt64.le_iff_toNat_le.mpr
          (Nat.le_of_not_gt (mt UInt64.lt_iff_toNat_lt.mpr ok))
        rw [subtract_ok le, Option.bind_some, highWord_eq]
    · split
      · rename_i fits
        rw [narrow_ok (Nat.le_trans fits (widths w).1), Option.bind_some,
          UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.ofNat_toNat, highWord_eq]
      · rfl

theorem lowCodeU_eq (w : UInt8) (l h x : UInt64) (step : Option Int64) (next : Resume) :
    lowCodeU w l h x step next = (lowerStepU w l h x step).next next := by
  cases step with
  | none => rfl
  | some off =>
    simp only [lowCodeU, whenSome, Option.map_some, lowerStepU, decide_eq_true_eq,
      sumTooBig_eq, upperU_exact, Option.bind_some]
    split
    · split
      · rfl
      · rename_i fits
        rw [narrow_ok (Nat.le_trans (Nat.le_of_not_gt fits) (widths w).1), Option.bind_some,
          UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.ofNat_toNat, lowWord_eq]
    · rename_i small
      have finish (mag : UInt64) :
          (if x ≥ mag then (subtract x mag).bind fun z => lowWord w l h z next
            else next none) =
          Cut.next next (if x ≥ mag then lowU w l h (x - mag) else .accept none) := by
        split
        · rename_i ok
          rw [subtract_ok ok, Option.bind_some, lowWord_eq]
        · rfl
      split
      · subst off
        exact finish 0
      · rename_i nonzero
        have negative : off.toInt < 0 := by
          simp only [gt_iff_lt, Int64.lt_iff_toInt_lt, ← Int64.toInt_inj, Int64.toInt_zero]
            at small nonzero
          omega
        rw [magnitude_exact negative, Option.bind_some]
        exact finish _

theorem compareBody_eq (s : Span) (a : Int64) (t : Span) (b : Int64) (bound : Bound) :
    compareBody s a t b bound = some (refineOffsets s a t b bound) := by
  cases s <;> cases t <;> try rfl
  all_goals
    simp only [compareBody, stepB_eq, highCodeI_eq, lowCodeI_eq, highCodeU_eq, lowCodeU_eq,
      Cut.next_both, refineOffsets]

theorem offsets_link : Control.link Products.library (excerpt kernel 395 475) =
    some (offsets :: Products.library) := by
  apply Control.link_eq
  erw [parsed_offsets]
  exact congrArg some (funext fun _ => compareBody_eq ..)

end Blood.Prove.Numeric.Kernel.Clamps
