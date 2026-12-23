import Blood.Prove.Stamped.Exclude

namespace Blood.Prove.Stamped
open Numeric

/-- Checked successor and predecessor at the unsigned endpoints. -/
def neU (w : UInt8) (l h v : UInt64) : Option NeResult :=
  if l = v ∧ h = v then some .conflict
  else if l = v then (narrow (l.toNat + 1)).map fun a => .narrowed (.unsigned w a h)
  else if h = v then (subtract h 1).map fun b => .narrowed (.unsigned w l b)
  else some .same

/-- Checked successor and predecessor at the signed endpoints. -/
def neI (w : UInt8) (l h v : Int64) : Option NeResult :=
  if l = v ∧ h = v then some .conflict
  else if l = v then (represent (l.toInt + 1)).map fun a => .narrowed (.signed w a h)
  else if h = v then (represent (h.toInt - 1)).map fun b => .narrowed (.signed w l b)
  else some .same

/-- Only an exact point of the same type authorizes pruning. -/
def tightenNe : Span → Span → Option NeResult
  | .unsigned w l h, .unsigned b x y =>
    if w = b ∧ x = y then neU w l h x else some .same
  | .signed w l h, .signed b x y =>
    if w = b ∧ x = y then neI w l h x else some .same
  | _, _ => some .same

private theorem neU_eq (w : UInt8) (l h v : UInt64) (order : l.toNat ≤ h.toNat) :
    let r := Range.mk ⟨.unsigned, w⟩ l.toNat h.toNat
    neU w l h v = some ((exclude r v.toNat).answer r) := by
  simp only [neU, exclude, Int.ofNat_inj, UInt64.toNat_inj]
  split
  · rfl
  split
  · have high := word_bound h
    have lt : l.toNat < h.toNat := by
      simp only [← UInt64.toNat_inj] at *
      omega
    rw [narrow_ok (Nat.le_trans lt high)]
    simp [Change.answer, Range.encode]
  split
  · have pos : 0 < h.toNat := by
      simp only [← UInt64.toNat_inj] at *
      omega
    have le : (1 : UInt64) ≤ h := UInt64.le_iff_toNat_le.mpr pos
    rw [subtract_ok le]
    have conv : ((h.toNat : Int) - 1).toNat = (h - 1).toNat := by
      rw [pred_exact pos]
      omega
    simp only [Option.map_some, Change.answer, Range.encode, conv,
      Int.toNat_natCast, UInt64.ofNat_toNat]
  · rfl

private theorem neI_eq (w : UInt8) (l h v : Int64) (order : l.toInt ≤ h.toInt) :
    let r := Range.mk ⟨.signed, w⟩ l.toInt h.toInt
    neI w l h v = some ((exclude r v.toInt).answer r) := by
  simp only [neI, exclude, ← Int64.toInt_inj]
  have a := fits_word l
  have b := fits_word h
  split
  · rfl
  split
  · have ok : Fits (l.toInt + 1) := by unfold Fits at *; omega
    simp only [represent, ok, ↓reduceIte, Option.map_some, Change.answer, Range.encode,
      Int64.ofInt_toInt]
  split
  · have ok : Fits (h.toInt - 1) := by unfold Fits at *; omega
    simp only [represent, ok, ↓reduceIte, Option.map_some, Change.answer, Range.encode,
      Int64.ofInt_toInt]
  · rfl

variable {r q : Range} {s t : Span}

theorem tightenNe_exact (a : s.decode = some r) (b : t.decode = some q) (good : r.Good) :
    tightenNe s t = some (if r.fmt = q.fmt ∧ q.lo = q.hi then
      (exclude r q.lo).answer r else .same) := by
  cases s <;> cases t <;> simp only [Span.decode, Option.some.injEq, reduceCtorEq] at a b <;>
    subst r <;> subst q
  · simp only [tightenNe, Format.mk.injEq, true_and, Int.ofNat_inj, UInt64.toNat_inj]
    split
    · exact neU_eq _ _ _ _ (Int.ofNat_le.mp good.2.1)
    · rfl
  · rfl
  · rfl
  · simp only [tightenNe, Format.mk.injEq, true_and, Int64.toInt_inj]
    split
    · exact neI_eq _ _ _ _ good.2.1
    · rfl

theorem tightenNe_image (a : s.decode = some r) (b : t.decode = some q) (good : r.Good)
    (same : r.fmt = q.fmt) (single : q.lo = q.hi) :
    (tightenNe s t).map (NeResult.apply r) = some ((exclude r q.lo).interval r) := by
  rw [tightenNe_exact a b good, ite_eq_left ⟨same, single⟩, Option.map_some, exclude_answer good]

end Blood.Prove.Stamped
