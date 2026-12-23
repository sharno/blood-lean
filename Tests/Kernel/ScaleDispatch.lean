import Tests.Kernel.ScaleQuotient
import Blood.Prove.Stamped.Dispatch

namespace Blood.Prove.Numeric.Kernel.Scales
open Blood.Surface.Tests Stamped Witness Clamps

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

/-- Match the fields of Narrowed before falling back to the result itself. -/
def returnSwapped (out : TightenResult) : Answer :=
  let fields := match out with
    | .narrowed a b => some (a, b, ())
    | .same | .conflict => none
  let first := fields.map (fun pair => some (TightenResult.narrowed pair.2.1 pair.1))
  ([first, some (some out)].findSome? id).join

theorem returnSwapped_eq (out : TightenResult) :
    returnSwapped out = some out.swap := by cases out <;> rfl

/-- Only one action is selected. For the reverse case a successful call
must still return through the result pattern. -/
def dispatchCode (s : Span) (a : Int64) (t : Span) (b c : Int64) : Answer :=
  let direct := if decide (a ≥ 2) then some (decide (b = 1)) else some false
  direct.bind fun useFirst =>
    if useFirst then (forward s a t c).bind some else
      let other := if decide (a = 1) then some (decide (b ≥ 2)) else some false
      other.bind fun useSecond =>
        if useSecond then (reverse t b s c).bind returnSwapped else some .same

/-- The selected Blood procedure, parameter and return types. -/
def dispatcher : Procedure :=
  ⟨⟨"tighten_scaled", [("ra", .tagged), ("sa", .sint), ("rb", .tagged), ("sb", .sint),
      ("c", .sint)], .tightening⟩, fun f =>
    refineScaled f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1⟩

theorem parsed_dispatch : Control.read variants dispatcher.header (excerpt kernel 631 647) =
    some (fun f => dispatchCode f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1) := by
  rw [Control.read, read_range 631 647 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨s, a, t, b, c, _⟩
  cases s <;> cases t <;> kernel_rfl

theorem dispatchCode_eq (s : Span) (a : Int64) (t : Span) (b c : Int64) :
    dispatchCode s a t b c = refineScaled s a t b c := by
  have branch (x y : Bool) : (if x then some y else some false) = some (x && y) := by
    cases x <;> rfl
  simp only [dispatchCode, branch, Option.bind_some]
  simp only [Bool.and_eq_true, decide_eq_true_eq, refineScaled, ge_iff_le]
  have flip : (reverse t b s c).bind returnSwapped = (reverse t b s c).map TightenResult.swap := by
    cases reverse t b s c with
    | none => rfl
    | some x => exact returnSwapped_eq x
  rw [flip]
  cases forward s a t c <;> rfl

theorem dispatch_link : Control.link variants (excerpt kernel 631 647) =
    some (dispatcher :: variants) := by
  apply Control.link_eq
  erw [parsed_dispatch]
  exact congrArg some (funext fun _ => dispatchCode_eq ..)

end Blood.Prove.Numeric.Kernel.Scales
