import Tests.Kernel.SignedSpan
import Blood.Prove.Stamped.Multiply

namespace Blood.Prove.Numeric.Kernel.Products
open Blood.Surface.Tests Stamped Tagged

set_option maxRecDepth 65536
set_option maxHeartbeats 3800000

private def lowTest (l p cap : UInt64) : Option Bool :=
  if decide (l > 0) then (divide cap l).bind fun n => some (decide (p > n))
  else some false

private def unsigned (w : UInt8) (l h p q : UInt64) : Option Verdict :=
  let cap := UInt64.ofNat (upperU w)
  (testProduct h q cap).bind fun ok =>
    if ok then some .holds else
      (lowTest l p cap).bind fun bad => if bad then some .breaks else some .unshown

private def signed (w : UInt8) (l h p q : Int64) : Option Verdict :=
  let cap := Int64.ofInt (upperI w)
  let tests := if decide (l < 0) then some true else some (decide (p < 0))
  tests.bind fun neg =>
    if neg then
      let out := signedProduct w l h p q
      if form (.maybe (.pair .sint .sint)) out == .present then some .holds else some .unshown
    else
      let cmp := if decide (h = 0) then some true
        else (signedQuotient (· / ·) cap h).bind fun d => some (decide (q ≤ d))
      cmp.bind fun ok => if ok then some .holds else some .unshown

/-- A wrap query with both implementation paths for signed values. -/
def multiplication : Procedure :=
  ⟨⟨"check_mul_nowrap", wrapParams, .verdict⟩,
    fun f => some (checkMul f.1 f.2.1 f.2.2.1 f.2.2.2.1)⟩

private theorem parsed : Control.read (product :: Verdicts.library)
    multiplication.header (excerpt kernel 726 748) =
      some (fun f => (query f.1 f.2.1 (unsigned f.1) (signed f.1) f.2.2.1 f.2.2.2.1).bind some) := by
  rw [Control.read, read_range 726 748 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨w, sign, s, t, _⟩
  cases sign <;> cases s <;> cases t <;> kernel_rfl

private theorem lowTest_eq (l p cap : UInt64) :
    lowTest l p cap = some (decide (cap.toNat < l.toNat * p.toNat)) := by
  by_cases zero : l = 0
  · subst l
    simp [lowTest]
  have pos : 0 < l.toNat := Nat.pos_of_ne_zero (by simpa [← UInt64.toNat_inj] using zero)
  have gt : l > 0 := UInt64.lt_iff_toNat_lt.mpr pos
  rw [lowTest, ite_eq_left (decide_eq_true gt), divide, ite_eq_right zero, Option.bind_some,
    Option.some.injEq, decide_eq_decide, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_div]
  have := Nat.le_div_iff_mul_le (x := p.toNat) (y := cap.toNat) pos
  rw [Nat.mul_comm]
  omega

private theorem unsigned_eq (w : UInt8) (l h p q : UInt64) :
    unsigned w l h p q = some (mulU w l h p q) := by
  simp only [unsigned, lowTest_eq, testProduct_eq, Option.bind_some, Interval.safeMul_iff,
    decide_eq_true_eq, upperU_exact, mulU]
  split <;> first | rfl | split <;> rfl

private theorem signed_eq (w : UInt8) (l h p q : Int64) :
    signed w l h p q = some (mulI w l h p q) := by
  have cap : Int64.ofInt (upperI w) ≠ Int64.minValue := by
    rw [ne_eq, ← Int64.toInt_inj, upperI_exact, Int64.toInt_minValue]
    have := widths w
    omega
  simp only [signed, or_else]
  simp only [Bool.or_eq_true, decide_eq_true_eq, mulI]
  split
  · cases signedProduct w l h p q <;> rfl
  · by_cases zero : h = 0
    · simp [zero]
    · simp only [zero, ↓reduceIte, signedQuotient, cap, false_or, decide_false,
        Bool.false_and, Bool.or_false, Bool.false_eq_true, Option.bind_some, decide_eq_true_eq]
      split <;> rfl

theorem multiplication_link : Control.link (product :: Verdicts.library) (excerpt kernel 726 748) =
    some (multiplication :: product :: Verdicts.library) := by
  apply Control.link_eq
  erw [parsed]
  apply congrArg some
  funext ⟨w, sign, s, t, _⟩
  have eq : query w sign (unsigned w) (signed w) s t = some (checkMul w sign s t) :=
    query_eq s t (unsigned_eq w) (signed_eq w)
  erw [eq]
  rfl

/-- Both block definitions complete the three arithmetic verdicts. -/
def module : Control.Module :=
  ⟨Verdicts.declarations, [productSource, excerpt kernel 726 748]⟩

/-- All 35 implementations in the extended library. -/
def library := multiplication :: product :: Verdicts.library

theorem complete : module.load = some library := by
  rw [module, Control.Module.load, Verdicts.exact_library, Option.bind_some,
    List.foldlM_cons, product_link]
  simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, multiplication_link]
  rfl

theorem preserves : Preserves library :=
  preserves_cons.mpr ⟨fun _ _ => ⟨_, rfl, True.intro⟩,
    preserves_cons.mpr ⟨product_preserves, Verdicts.preserves⟩⟩

theorem sound {h : Header} (known : h ∈ library.map Procedure.header)
    {args : Frame h.params} (ok : ValidFrame h.params args) :
    ∃ v, module.execute h args = some v ∧ h.result.Valid v :=
  Control.sound complete preserves known ok

theorem multiply {s t : Span} {a b : Range} {x y : Int} (w : UInt8) (sign : Bool)
    (left : s.decode = some a) (right : t.decode = some b)
    (hx : a.Holds x) (hy : b.Holds y) :
    ∃ v : Verdict, module.execute multiplication.header (w, sign, s, t, ()) = some v ∧
      v.Sound ((format w sign).Fits (x*y)) := by
  erw [Control.execute_eq (p := multiplication) complete rfl]
  exact ⟨_, rfl, mul_sound left right hx hy⟩

end Blood.Prove.Numeric.Kernel.Products
