import Tests.Kernel.OffsetSource

namespace Blood.Prove.Numeric.Kernel.Clamps
open Blood.Surface.Tests Stamped Witness

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

/-- Relational clamp with both offsets in the header. -/
def offsets : Procedure :=
  ⟨⟨"tighten_spans", [("ra", .tagged), ("ao", .sint), ("rb", .tagged), ("bo", .sint),
      ("bound", .bound)], .tightening⟩, fun f =>
    some (refineOffsets f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1)⟩

-- Specialize only the already computed ordered result. The link proof below
-- reinstates the call with its actual arguments by definitional equality.
private def withBounds (s t : Span) (a b : Int64) (kind : Bound) (out : OrderedTighten) : Answer := do
  let fixed : Procedure := ⟨ordered.header, fun _ => some out⟩
  let lib := fixed :: Products.library
  let p ← (updateTree 459 480).bind (Control.lower lib)
  if same : p.header = offsets.header then
    let run : offsets.header.Body := same ▸ p.body
    run (s, a, t, b, kind, ())
  else none

private theorem unsigned_result (w v : UInt8) (l h p q : UInt64) (a b : Int64) (kind : Bound) (out : OrderedTighten) :
    withBounds (.unsigned w l h) (.unsigned v p q) a b kind out =
      some (recover (.unsigned w l) (fun x => .unsigned v x q) out) := by
  cases out with
  | conflict => kernel_rfl
  | bounds high low => cases high <;> cases low <;> kernel_rfl

private theorem signed_result (w v : UInt8) (l h p q : Int64) (a b : Int64) (kind : Bound) (out : OrderedTighten) :
    withBounds (.signed w l h) (.signed v p q) a b kind out =
      some (recover (fun x => .signed w l (unbiasInt x)) (fun x => .signed v (unbiasInt x) q)
        out) := by
  cases out with
  | conflict => kernel_rfl
  | bounds high low => cases high <;> cases low <;> kernel_rfl

theorem offsets_link : Control.link (ordered :: Products.library) (excerpt kernel 459 480) =
    some (offsets :: ordered :: Products.library) := by
  apply Control.link_eq
  rw [Control.read, read_update 459 480 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨s, a, t, b, kind, _⟩
  change _ = some (refineOffsets s a t b kind)
  cases s <;> cases t
  case unsigned.unsigned w l h v p q =>
    rw [refineOffsets, ← unsigned_result w v l h p q a b kind]
    kernel_rfl
  case signed.signed w l h v p q =>
    rw [refineOffsets, ← signed_result w v l h p q a b kind]
    kernel_rfl
  all_goals kernel_rfl

end Blood.Prove.Numeric.Kernel.Clamps
