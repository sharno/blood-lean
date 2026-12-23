import Tests.Kernel.Transfers
import Blood.Prove.Stamped.Disequality

namespace Blood.Prove.Numeric.Kernel.Tagged
open Blood.Surface.Tests Stamped

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

/-- An optional guard followed by one unconditional fallback. Evaluation
stops both when the guard fails to compute and when the body fails. -/
def guardedChoice {α : Type} (guard : Option Bool) (body fallback : Option α) : Option α :=
  let selected := match guard with
    | some true => some body
    | some false => none
    | none => some none
  ([selected, some fallback].findSome? id).join

theorem choice_eq {α : Type} (a b : Bool) (body fallback : Option α) :
    guardedChoice (if a then some b else some false) body fallback =
      if a && b then body else fallback := by
  cases a <;> cases b <;> rfl

private def box (s : Option Span) : Option NeResult :=
  (show Option (Span × Unit) from do return (← s, ())).map fun f => .narrowed f.1

private def neUnsigned (w : UInt8) (lo hi value : UInt64) : Option NeResult :=
  (if decide (lo = value) then some (decide (hi = value)) else some false).bind fun conflict =>
    if conflict then some .conflict
    else if decide (lo = value) then
      box (buildTriple Span.unsigned (some w) (narrow (lo.toNat + 1)) (some hi))
    else if decide (hi = value) then
      box (buildTriple Span.unsigned (some w) (some lo) (subtract hi 1))
    else some .same

private def neSigned (w : UInt8) (lo hi value : Int64) : Option NeResult :=
  (if decide (lo = value) then some (decide (hi = value)) else some false).bind fun conflict =>
    if conflict then some .conflict
    else if decide (lo = value) then
      box (buildTriple Span.signed (some w) (represent (lo.toInt + 1)) (some hi))
    else if decide (hi = value) then
      box (buildTriple Span.signed (some w) (some lo) (represent (hi.toInt - 1)))
    else some .same

private def neBody : Span → Span → Option NeResult
  | .unsigned w l h, .unsigned v x y =>
    guardedChoice (if decide (w = v) then some (decide (x = y)) else some false)
      (neUnsigned w l h x) (some .same)
  | .signed w l h, .signed v x y =>
    guardedChoice (if decide (w = v) then some (decide (x = y)) else some false)
      (neSigned w l h x) (some .same)
  | _, _ => some .same

/-- Apply a disequality to a possibly singleton argument. -/
def ne : Procedure :=
  ⟨⟨"tighten_ne_const", [("r", .tagged), ("k", .tagged)], .neResult⟩,
    fun f => tightenNe f.1 f.2.1⟩

private theorem parsed :
    read [] ne.header (excerpt kernel 653 669) = some (fun f => neBody f.1 f.2.1) := by
  rw [read, read_range 653 669 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨s, t, _⟩
  cases s <;> cases t <;> kernel_rfl

private theorem neUnsigned_eq (w : UInt8) (l h v : UInt64) :
    neUnsigned w l h v = neU w l h v := by
  simp only [neUnsigned, and_then]
  simp only [neU, Bool.and_eq_true, decide_eq_true_eq]
  split
  · rfl
  split
  · cases narrow (l.toNat + 1) <;> rfl
  split
  · cases subtract h 1 <;> rfl
  · rfl

private theorem neSigned_eq (w : UInt8) (l h v : Int64) :
    neSigned w l h v = neI w l h v := by
  simp only [neSigned, and_then]
  simp only [neI, Bool.and_eq_true, decide_eq_true_eq]
  split
  · rfl
  split
  · cases represent (l.toInt + 1) <;> rfl
  split
  · cases represent (h.toInt - 1) <;> rfl
  · rfl

theorem ne_link : link [] (excerpt kernel 653 669) = some [ne] := by
  apply link_eq
  erw [parsed]
  apply congrArg some
  funext ⟨s, t, _⟩
  cases s <;> cases t <;> try rfl
  all_goals
    simp only [neBody, choice_eq, tightenNe, neUnsigned_eq, neSigned_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq]

private theorem answer_valid {r : Range} (good : r.Good) (k : Int) :
    Kind.neResult.Valid ((exclude r k).answer r) := by
  cases h : exclude r k with
  | same | empty => exact True.intro
  | raiseLow =>
    have bounds : Range.Good { r with lo := r.lo + 1 } :=
      (exclude_bounds good (k := k) (by rw [h]; rfl)).1
    exact of_decoded (decode_encode bounds) bounds
  | lowerHigh =>
    have bounds : Range.Good { r with hi := r.hi - 1 } :=
      (exclude_bounds good (k := k) (by rw [h]; rfl)).1
    exact of_decoded (decode_encode bounds) bounds

theorem ne_preserves : ne.Preserves := by
  rintro ⟨s, t, _⟩ ok
  change ∃ x, tightenNe s t = some x ∧ Kind.neResult.Valid x
  cases a : s.decode with
  | none => cases s <;> cases t <;> first | contradiction | exact ⟨_, rfl, True.intro⟩
  | some r =>
    cases b : t.decode with
    | none => cases s <;> cases t <;> first | contradiction | exact ⟨_, rfl, True.intro⟩
    | some q =>
      have valid : s.Valid := ok.1
      rw [tightenNe_exact a b (valid r a)]
      split
      · exact ⟨_, rfl, answer_valid (valid r a) q.lo⟩
      · exact ⟨_, rfl, True.intro⟩

end Blood.Prove.Numeric.Kernel.Tagged
