import Tests.Kernel.Verdicts
import Blood.Prove.Numeric.Control.Link
import Blood.Prove.Stamped.Product

namespace Blood.Prove.Numeric.Kernel.Products
open Blood.Surface.Tests Stamped
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

/-- Full signature of the helper imported from kernel/propagate.blood. -/
def product : Procedure :=
  ⟨⟨"signed_mul_span", [("bits", .byte), ("ll", .sint), ("lh", .sint), ("rl", .sint),
      ("rh", .sint)], .maybe (.pair .sint .sint)⟩, fun f =>
    some (signedProduct f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1)⟩

private abbrev Result := Option (Option (Int64 × Int64))

private def given (p : Option Int64) (next : Int64 → Result) : Result :=
  match p.map (fun a => (a, ())) with
  | none => some none
  | some f => next f.1

private def pick (b : Bool) (x y : Int64) (next : Int64 → Result) :=
  if b then next x else next y

private def finish (w : UInt8) (mn mx : Int64) : Result :=
  (if decide (mn ≥ Int64.ofInt (lowerI w)) then some (decide (mx ≤ Int64.ofInt (upperI w)))
   else some false).bind fun ok => if ok then some (some (mn, mx)) else some none

private def scan (w : UInt8) (a b c d : Int64) :=
  pick (decide (a < b)) a b fun l =>
  pick (decide (c < l)) c l fun l =>
  pick (decide (d < l)) d l fun mn =>
  pick (decide (a > b)) a b fun h =>
  pick (decide (c > h)) c h fun h =>
  pick (decide (d > h)) d h fun mx => finish w mn mx

private def body (w : UInt8) (l h p q : Int64) :=
  let bad := if decide (w = 0) then some true else some (decide (w > 64))
  let bad := bad.bind fun invalid => if invalid then some true else some (decide (l > h))
  let bad := bad.bind fun invalid => if invalid then some true else some (decide (p > q))
  bad.bind fun invalid =>
    if invalid then some none else
      given (checkedMul l p) fun a =>
      given (checkedMul l q) fun b =>
      given (checkedMul h p) fun c =>
      given (checkedMul h q) fun d => scan w a b c d

private theorem parsed : Control.read Verdicts.library product.header productSource =
    some (fun f => body f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1) := by
  refine function_eq (by decide +kernel) ?_
  rintro ⟨w, l, h, p, q, _⟩
  kernel_rfl

private theorem pick_eq (b : Bool) (x y : Int64) (next : Int64 → Result) :
    pick b x y next = next (if b then x else y) := by cases b <;> rfl

private theorem scan_eq (w : UInt8) (a b c d : Int64) :
    scan w a b c d = some (checkCorners w a b c d) := by
  simp only [scan, pick_eq, finish, and_then]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, Int64.le_iff_toInt_le,
    lowerI_exact, upperI_exact, checkCorners, smaller, larger]
  exact (apply_ite some _ _ _).symm

private theorem given_eq (x : Option Int64) (f : Int64 → Option (Int64 × Int64)) :
    given x (fun y => some (f y)) = some (x.bind f) := by cases x <;> rfl

private theorem body_eq (w : UInt8) (l h p q : Int64) :
    body w l h p q = some (signedProduct w l h p q) := by
  simp only [body, or_else, scan_eq, given_eq]
  simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, or_assoc, signedProduct]
  split <;> rfl

theorem product_link : Control.link Verdicts.library productSource = some (product :: Verdicts.library) := by
  apply Control.link_eq
  erw [parsed]
  exact congrArg some (funext fun _ => body_eq ..)

theorem product_preserves : product.Preserves := by
  intro args _
  exact ⟨_, rfl, fun _ _ => ⟨True.intro, True.intro⟩⟩

/-- The first block in the extension can be executed separately. -/
def source : Control.Module := ⟨Verdicts.declarations, [productSource]⟩

theorem exact_library : source.load = some (product :: Verdicts.library) := by
  rw [source, Control.Module.load, Verdicts.exact_library, Option.bind_some,
    List.foldlM_cons, product_link]
  rfl

/-- Acceptance by the parsed procedure is equivalent to the universal
arithmetic condition over the whole rectangle of input values. -/
theorem accepts (w : UInt8) (l h p q : Int64) :
    (source.execute product.header (w, l, h, p, q, ())).map Option.isSome = some true ↔
      (0 < w.toNat ∧ w.toNat ≤ 64 ∧ l.toInt ≤ h.toInt ∧ p.toInt ≤ q.toInt) ∧
      ∀ x y, l.toInt ≤ x ∧ x ≤ h.toInt → p.toInt ≤ y ∧ y ≤ q.toInt →
        Format.Fits ⟨.signed, w⟩ (x*y) := by
  erw [Control.execute_eq (p := product) exact_library rfl]
  exact ⟨fun h => (signedProduct_accepts ..).mp (Option.some.inj h),
    fun h => congrArg some ((signedProduct_accepts ..).mpr h)⟩

end Blood.Prove.Numeric.Kernel.Products
