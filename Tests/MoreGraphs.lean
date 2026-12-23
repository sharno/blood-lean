import Blood.Scalar.Scan
import Tests.Fixtures

/-! Additional functions pass through the same general proof without
individual lemmas about the concrete execution of any graph. -/
namespace Blood.Scalar.Sample
open Blood.Compiler (Body verify)
open Blood.Compiler.Fixtures

private def x : Expr .binary := .var .left
private def y : Expr .binary := .var .right

private def words (name : String) (e : Expr .binary) (mode : Mode := .checked) : Definition :=
  ⟨name, .binary, mode, e⟩

/-- Independent source expressions for the additional closed probes. -/
def more : List (Definition × Body) :=
  [(words "wordSub" (.binary .sub x y), wordSub),
   (words "wordMul" (.binary .mul x y), wordMul),
   (words "wordMod" (.binary .rem x y), wordMod),
   (words "rightShift" (.binary .shr x y), rightShift),
   (words "wordOr" (.binary .bitOr x y), wordOr),
   (words "wordAnd" (.binary .bitAnd x y), wordAnd),
   (words "wrapSub" (.binary .sub x y) .wrap, wrapSub),
   (words "wrapMul" (.binary .mul x y) .wrap, wrapMul),
   (words "wrapShift" (.binary .bitXor (.binary .shl x y) (.binary .shr x y)) .wrap, wrapShift),
   (words "wrapDiv" (.binary .div x y) .wrap, wrapDiv),
   (words "trapOrder" (.binary .add (.binary .div x y) (.binary .sub y x)), trapOrder),
   (words "safeDiv" (.ifGt y (.lit 0) (.binary .div x y) x), safeDiv),
   (words "nestedOps" (.binary .mul (.ifGt x y (.binary .sub x y) (.binary .sub y x))
      (.lit 2)), nestedOps),
   (⟨"nestedSlice", .slice, .checked, .read (.read (.var .index))⟩, nestedSlice)]

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem more_checked : more.all (fun (source, b) =>
    Recover.check source b 4 && (verify b 32).isSome && b.scalarBody) = true := by
  decide +kernel

theorem more_validated {s : Definition} {b : Body} (member : (s, b) ∈ more)
    (args : Inputs s.abi) (outside : Nat) :
    Nonempty (Compiler.Verified b) ∧ b.scalarBody = true ∧
    graph b (memory s.abi args outside) = some (answer (s.call args)) := by
  have ok := List.all_eq_true.mp more_checked (s, b) member
  simp only [Bool.and_eq_true] at ok
  exact ⟨⟨(verify b 32).get ok.1.2⟩, ok.2, Recover.correct ok.1.1 args outside⟩

-- A common invalid reordering still produces the same sum on the normal
-- path. With (1, 0) it changes the first trap from division to overflow.
private def reversed := words "reversed" (.binary .add (.binary .sub y x) (.binary .div x y))
example : Recover.check reversed trapOrder 4 = false := by decide
example : answer (reversed.call (1, 0)) = .overflow := by decide
example : graph trapOrder (pair 1 0) = some .division := by decide
example : graph safeDiv (pair 7 0) = some (.value 7) := by decide

end Blood.Scalar.Sample
