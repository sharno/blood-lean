import Tests.Kernel.ScaleSigned

namespace Blood.Prove.Numeric.Kernel.Scales
open Blood.Surface.Tests Stamped Witness Clamps

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

/-- When a product or sum overflows the right change is skipped. -/
def topCode (v : UInt8) (p q h k c : Int64) (next : Resume) : Answer :=
  bothSome (checkedMul h k) (fun prod => checkedAdd prod c)
    (fun top => highSigned v p q top next) (next none)

/-- Only the positive difference contributes to the lower bound.
The widened case can leave the entire function inside an initializer. -/
def needCode (w : UInt8) (l h p k c : Int64) (next : Resume) : Answer :=
  let resume := fun v => whenSome v (fun z => lowSigned w l h z next) (next none)
  matchWord (checkedSub p c)
    (fun d => if decide (d > 0) then resume (ceilDivPos d k) else resume none)
    (let good := if decide (p ≥ 0) then some (decide (c < 0)) else some false
     good.bind fun ok =>
       if ok then
         (magnitude c).bind fun mag =>
           (narrow (p.toUInt64.toNat + mag.toNat)).bind fun sum =>
             let part := (subtract sum 1).bind (divide · k.toUInt64)
             (part.bind (fun q => narrow (q.toNat + 1))).bind fun num =>
               if decide (num > h.toUInt64) then some .conflict else resume (some num.toInt64)
       else resume none)

/-- Check widths, update the right upper endpoint, then the left lower endpoint. -/
def backI (s : Span) (k : Int64) (t : Span) (c : Int64) : Answer :=
  match s, t with
  | .signed u l h, .signed v p q =>
    let early := more (some (decide (u ≠ v))) (decide (k < 2))
    let stop := more (more early (decide (l < 0))) (decide (p < 0))
    stop.bind fun skip =>
      if skip then some .same else
        topCode v p q h k c fun b =>
          needCode u l h p k c fun a => some (changes a b)
  | _, _ => some .same

/-- The reverse signed solver. -/
def signedReverse := scaleProc "tighten_le_scaled_signed" backwardI

theorem parsed_backward : Control.read (signedForward :: Clamps.library)
    signedReverse.header (excerpt kernel 602 628) =
    some (fun f => backI f.1 f.2.1 f.2.2.1 f.2.2.2.1) := by
  rw [Control.read, read_update 602 628 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨s, k, t, c, _⟩
  cases s <;> cases t <;> kernel_rfl

theorem topCode_eq (v : UInt8) (p q h k c : Int64) (next : Resume) :
    topCode v p q h k c next = (topI v p q h k c).next next := by
  rw [topCode, bothSome_eq, topI]
  cases (checkedMul h k).bind (fun r => checkedAdd r c) with
  | none => rfl
  | some z => exact highSigned_eq ..

private theorem needOpt_eq (w : UInt8) (l h : Int64) (v : Option Int64) (next : Resume) :
    whenSome v (fun z => lowSigned w l h z next) (next none) =
      (whenPositive w l h v).next next := by
  cases v with
  | none => rfl
  | some z => exact lowSigned_eq ..

theorem needCode_eq (w : UInt8) (l h p k c : Int64) (next : Resume) :
    needCode w l h p k c next = (needI w l h p k c).bind (Cut.next next) := by
  simp only [needCode, matchWord_eq, needOpt_eq, needI]
  cases checkedSub p c with
  | some d =>
    simp only [Option.elim_some, gt_iff_lt, decide_eq_true_eq]
    split <;> rfl
  | none =>
    by_cases nonneg : 0 ≤ p <;> simp only [nonneg, decide_eq_true_eq, true_and, false_and,
      ↓reduceIte, Option.elim_none, Option.bind_some]
    · split
      · simp only [needWide, ceilingWord, Option.bind_eq_bind, Option.bind_assoc]
        iterate 5 (congr 1; funext)
        split <;> rfl
      · rfl
    · rfl

theorem backI_eq (s : Span) (k : Int64) (t : Span) (c : Int64) :
    backI s k t c = backwardI s k t c := by
  cases s <;> cases t <;> try rfl
  simp only [backI, more_eq, Option.bind_some, Bool.or_eq_true, decide_eq_true_eq,
    or_assoc, backwardI, topCode_eq, needCode_eq, Cut.finishRight]

theorem signedReverse_link : Control.link (signedForward :: Clamps.library) (excerpt kernel 602 628) =
    some (signedReverse :: signedForward :: Clamps.library) := by
  apply Control.link_eq
  erw [parsed_backward]
  exact congrArg some (funext fun _ => backI_eq ..)

/-- The two signed scale directions depend on the arithmetic library
but have no dependency on the unsigned scale routines. -/
def signedLib := signedReverse :: signedForward :: Clamps.library

/-- Append the exact signed source definitions to the verified module. -/
def signedModule :=
  (Clamps.module.append (excerpt kernel 526 555)).append (excerpt kernel 602 628)

theorem signed_exact : signedModule.load = some signedLib :=
  Control.Module.load_append (Control.Module.load_append Clamps.exact_library signedForward_link) signedReverse_link

theorem signed_preserves : Preserves signedLib := by
  apply preserves_cons.mpr
  refine ⟨?_, preserves_cons.mpr ⟨?_, Clamps.preserves⟩⟩
  · rintro ⟨s, k, t, c, _⟩ ok
    exact valid_solution (backwardI_sound (s := s) (t := t) ok.1 ok.2.2.1 k c)
  · rintro ⟨s, k, t, c, _⟩ ok
    exact valid_solution (forwardI_sound (s := s) (t := t) ok.1 ok.2.2.1 k c)

variable {s t : Span}

theorem signed_forward (left : s.Valid) (right : t.Valid) (k c : Int64) :
    Solves s t (inequality k.toInt 1 c.toInt)
      (signedModule.execute signedForward.header (s, k, t, c, ())) := by
  erw [Control.execute_eq (p := signedForward) signed_exact rfl]
  exact forwardI_sound left right k c

theorem signed_backward (left : s.Valid) (right : t.Valid) (k c : Int64) :
    Solves s t (backward k.toInt c.toInt)
      (signedModule.execute signedReverse.header (s, k, t, c, ())) := by
  erw [Control.execute_eq (p := signedReverse) signed_exact rfl]
  exact backwardI_sound left right k c

end Blood.Prove.Numeric.Kernel.Scales
