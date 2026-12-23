import Blood.Scalar.Scan
import Tests.Fixtures

/-! Additional functions pass through the same general proof without
individual lemmas about the concrete execution of any graph. -/
namespace Blood.Scalar.Sample
open Blood.Compiler (Body verify)

private def x : Expr .binary := .var .left
private def y : Expr .binary := .var .right

private def words (name : String) (e : Expr .binary) (mode : Mode := .checked) : Definition :=
  ⟨name, .binary, mode, e⟩

/-- Source of the `wordSub` probe. -/
def wordSub : Definition := words "wordSub" (.binary .sub x y)

/-- Source of the `wordMul` probe. -/
def wordMul : Definition := words "wordMul" (.binary .mul x y)

/-- Source of the `wordMod` probe. -/
def wordMod : Definition := words "wordMod" (.binary .rem x y)

/-- Source of the `rightShift` probe. -/
def rightShift : Definition := words "rightShift" (.binary .shr x y)

/-- Source of the `wordOr` probe. -/
def wordOr : Definition := words "wordOr" (.binary .bitOr x y)

/-- Source of the `wordAnd` probe. -/
def wordAnd : Definition := words "wordAnd" (.binary .bitAnd x y)

/-- Source of the `wrapSub` probe. -/
def wrapSub : Definition := words "wrapSub" (.binary .sub x y) .wrap

/-- Source of the `wrapMul` probe. -/
def wrapMul : Definition := words "wrapMul" (.binary .mul x y) .wrap

/-- Source of the `wrapShift` probe. -/
def wrapShift : Definition := words "wrapShift" (.binary .bitXor (.binary .shl x y) (.binary .shr x y)) .wrap

/-- Source of the `wrapDiv` probe. -/
def wrapDiv : Definition := words "wrapDiv" (.binary .add (.binary .div x y) (.lit 1)) .wrap

/-- Source of the `trapOrder` probe. -/
def trapOrder : Definition := words "trapOrder" (.binary .add (.binary .div x y) (.binary .sub y x))

/-- Source of the `safeDiv` probe. -/
def safeDiv : Definition := words "safeDiv" (.ifGt y (.lit 0) (.binary .div x y) x)

/-- Source of the `nestedOps` probe. -/
def nestedOps : Definition := words "nestedOps" (.binary .mul (.ifGt x y (.binary .sub x y) (.binary .sub y x))
      (.lit 2))

/-- Source of the `nestedSlice` probe. -/
def nestedSlice : Definition := ⟨"nestedSlice", .slice, .checked, .read (.read (.var .index))⟩

/-- All additional source and checked-body pairs. -/
def more : List (Definition × Body) :=
  [(wordSub, Compiler.Fixtures.wordSub),
   (wordMul, Compiler.Fixtures.wordMul),
   (wordMod, Compiler.Fixtures.wordMod),
   (rightShift, Compiler.Fixtures.rightShift),
   (wordOr, Compiler.Fixtures.wordOr),
   (wordAnd, Compiler.Fixtures.wordAnd),
   (wrapSub, Compiler.Fixtures.wrapSub),
   (wrapMul, Compiler.Fixtures.wrapMul),
   (wrapShift, Compiler.Fixtures.wrapShift),
   (wrapDiv, Compiler.Fixtures.wrapDiv),
   (trapOrder, Compiler.Fixtures.trapOrder),
   (safeDiv, Compiler.Fixtures.safeDiv),
   (nestedOps, Compiler.Fixtures.nestedOps),
   (nestedSlice, Compiler.Fixtures.nestedSlice)]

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
example : Recover.check reversed Compiler.Fixtures.trapOrder 4 = false := by decide
example : answer (reversed.call (1, 0)) = .overflow := by decide
example : graph Compiler.Fixtures.trapOrder (pair 1 0) = some .division := by decide
example : graph Compiler.Fixtures.safeDiv (pair 7 0) = some (.value 7) := by decide

end Blood.Scalar.Sample
