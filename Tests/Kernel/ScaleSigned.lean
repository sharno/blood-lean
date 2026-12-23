import Tests.Kernel.OffsetFacts
import Blood.Prove.Stamped.ReverseSigned

namespace Blood.Prove.Numeric.Kernel.Scales
open Blood.Surface.Tests Stamped Witness Clamps

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

/-- Shared header for the four one-scale constraint solvers. -/
def scaleProc (name : String) (op : Span → Int64 → Span → Int64 → Answer) : Procedure :=
  ⟨⟨name, [("ra", .tagged), ("scale", .sint), ("rb", .tagged), ("c", .sint)], .tightening⟩,
    fun f => op f.1 f.2.1 f.2.2.1 f.2.2.2.1⟩

/-- An `if` with two optional payloads, where the second uses the first. -/
def bothSome (first : Option Int64) (second : Int64 → Option Int64)
    (yes : Int64 → Answer) (no : Answer) : Answer :=
  let test : Option (Option (Int64 × Int64 × Unit)) := do
    let some left ← some (first.map (fun x => (x, ()))) | return none
    return (← some ((second left.1).map (fun y => (y, ())))).map (fun right => (right.1, left))
  test.bind fun accepted =>
    match accepted with
    | none => no
    | some localWords => yes localWords.1

theorem bothSome_eq (first : Option Int64) (second : Int64 → Option Int64)
    (yes : Int64 → Answer) (no : Answer) :
    bothSome first second yes no = (first.bind second).elim no yes := by
  cases first with
  | none => rfl
  | some x =>
    simp only [bothSome, Option.bind_eq_bind, Option.map_some, Option.bind_some]
    cases second x <;> rfl

/-- Check a signed upper endpoint before recording a local write. -/
def highSigned (w : UInt8) (l h z : Int64) (next : Resume) : Answer :=
  if decide (z < l) then some .conflict
  else if decide (z < h) then next (some (.signed w l z)) else next none

/-- Check a signed lower endpoint before recording a local write. -/
def lowSigned (w : UInt8) (l h z : Int64) (next : Resume) : Answer :=
  if decide (z > h) then some .conflict
  else if decide (z > l) then next (some (.signed w z h)) else next none

theorem highSigned_eq (w : UInt8) (l h z : Int64) (next : Resume) :
    highSigned w l h z next = (highI w l h z).next next := by
  simp only [highSigned, highI, decide_eq_true_eq]
  split <;> first | rfl | split <;> rfl

theorem lowSigned_eq (w : UInt8) (l h z : Int64) (next : Resume) :
    lowSigned w l h z next = (lowI w l h z).next next := by
  simp only [lowSigned, lowI, gt_iff_lt, decide_eq_true_eq]
  split <;> first | rfl | split <;> rfl

/-- Blood first computes a possible reach and then tests the optional result. -/
def reachCode (w : UInt8) (l h q k c : Int64) (next : Resume) : Answer :=
  let cap := Int64.ofInt (upperI w)
  let resume := fun v =>
    whenSome v (fun raw =>
      if decide (raw > cap) then highSigned w l h cap next
      else highSigned w l h raw next) (next none)
  matchWord (checkedAdd q c) (fun top => resume (floorDivPos top k))
    (let good := if decide (q ≥ 0) then some (decide (c > 0)) else some false
     good.bind fun ok =>
       if ok then
         let sum := narrow (q.toUInt64.toNat + c.toUInt64.toNat)
         let quot := sum.bind (divide · k.toUInt64)
         let signed := quot.bind (fun z => some z.toInt64)
         (signed.bind fun z => some (some z)).bind resume
       else resume none)

/-- Conditional right floor update, with the two signed clamps. -/
def floorCode (w : UInt8) (p q l k c : Int64) (next : Resume) : Answer :=
  let cap := Int64.ofInt (upperI w)
  bothSome (checkedMul l k) (fun x => checkedSub x c) (fun raw =>
    if decide (raw > cap) then lowSigned w p q cap next
    else if decide (raw < 0) then lowSigned w p q 0 next
    else lowSigned w p q raw next) (next none)

/-- Short circuiting OR evaluates each predicate at most once. -/
def more (x : Option Bool) (y : Bool) : Option Bool :=
  x.bind fun truth => if truth then some true else some y

/-- The source branch order for the forward signed routine. -/
def frontI (s : Span) (k : Int64) (t : Span) (c : Int64) : Answer :=
  match s, t with
  | .signed u l h, .signed v p q =>
    let stop := more (more (some (decide (k < 2))) (decide (l < 0))) (decide (p < 0))
    stop.bind fun skip =>
      if skip then some .same else
        reachCode u l h q k c fun a =>
          floorCode v p q l k c fun b => some (changes a b)
  | _, _ => some .same

/-- The forward signed solver. -/
def signedForward := scaleProc "tighten_scaled_signed" forwardI

theorem parsed_forward : Control.read Clamps.library signedForward.header (excerpt kernel 526 555) =
    some (fun f => frontI f.1 f.2.1 f.2.2.1 f.2.2.2.1) := by
  rw [Control.read, read_update 526 555 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨s, k, t, c, _⟩
  cases s <;> cases t <;> kernel_rfl

theorem floorCode_eq (w : UInt8) (p q l k c : Int64) (next : Resume) :
    floorCode w p q l k c next = (clipFloor w p q (rawFloor l k c)).next next := by
  rw [floorCode, bothSome_eq, rawFloor]
  cases (checkedMul l k).bind (fun x => checkedSub x c) with
  | none => rfl
  | some z =>
    simp only [Option.elim_some, clipFloor, lowSigned_eq, decide_eq_true_eq, gt_iff_lt,
      Int64.lt_iff_toInt_lt, upperI_exact]
    grind

private theorem reachOpt_eq (w : UInt8) (l h : Int64) (v : Option Int64) (next : Resume) :
    whenSome v (fun raw =>
      if decide (raw > Int64.ofInt (upperI w)) then highSigned w l h (Int64.ofInt (upperI w)) next
      else highSigned w l h raw next) (next none) = (clipReach w l h v).next next := by
  cases v with
  | none => rfl
  | some z =>
    simp only [whenSome, Option.map_some, clipReach, highSigned_eq, decide_eq_true_eq, gt_iff_lt,
      Int64.lt_iff_toInt_lt, upperI_exact]
    split <;> rfl

theorem reachCode_eq (w : UInt8) (l h q k c : Int64) (next : Resume) :
    reachCode w l h q k c next =
      (rawReach q c k).bind fun z => (clipReach w l h z).next next := by
  simp only [reachCode, matchWord_eq, reachOpt_eq, rawReach]
  cases checkedAdd q c with
  | some => rfl
  | none =>
    by_cases nonneg : 0 ≤ q <;> simp only [nonneg, decide_eq_true_eq, gt_iff_lt,
      true_and, false_and, ↓reduceIte,
      Option.elim_none, Option.bind_eq_bind, Option.bind_assoc, Option.bind_some]
    · split
      · rw [Option.bind_assoc]
        congr 1
        funext
        rw [Option.bind_assoc]
        rfl
      · rfl
    · rfl

theorem more_eq (a b : Bool) : more (some a) b = some (a || b) := by cases a <;> rfl

theorem frontI_eq (s : Span) (k : Int64) (t : Span) (c : Int64) :
    frontI s k t c = forwardI s k t c := by
  cases s <;> cases t <;> try rfl
  rename_i u l h v p q
  simp only [frontI, more_eq, Option.bind_some, Bool.or_eq_true, decide_eq_true_eq,
    or_assoc, forwardI, reachCode_eq, floorCode_eq, Cut.next_both]
  split
  · rfl
  · cases rawReach q c k <;> rfl

theorem signedForward_link : Control.link Clamps.library (excerpt kernel 526 555) =
    some (signedForward :: Clamps.library) := by
  apply Control.link_eq
  erw [parsed_forward]
  exact congrArg some (funext fun _ => frontI_eq ..)

end Blood.Prove.Numeric.Kernel.Scales
