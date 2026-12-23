import Blood.Scalar.Translation
import Tests.Fixtures

/-! Symbolic evaluation of the exported pre-codegen graphs. This layer
runs the actual slot and availability checks as well as the payload actions. -/
namespace Blood.Compiler.Sample
open Fixtures Machine
open Blood.LLVM (Answer)
open Blood.Scalar

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem wrapped_result (x : U64) :
    graph wrapped (pair x.val 0) = some (.value ((x.val + 1) % modulus)) := by rfl

-- These two continuations let 'change' expose a symbolic operand while
-- Lean checks the entire concrete prefix and its ownership transitions.
private def finish (s : Store Place) (rest : List Op) (after : Except Trap Memory) :
    Option (Except Trap Frame) :=
  match after with
  | .error reason => some (.error reason)
  | .ok next => instructions rest ⟨s, next⟩

private def continueWith (s : Store Place) (m : Memory) (dst : Nat) (rest : List Op)
    (result : Except Trap Nat) : Option (Except Trap Frame) :=
  finish s rest (match result with
    | .ok n => .ok (m.write (temp dst) n)
    | .error reason => .error reason)

theorem checked_result (x : U64) :
    graph checkedAdd (pair x.val 0) =
      some (if x.val + 1 < modulus then .value (x.val + 1) else .overflow) := by
  change Option.bind (Option.bind (Option.bind
    (continueWith _ _ 2 [] (if x.val + 1 < modulus then .ok (x.val + 1) else .error .overflow)) _) _) _ = _
  by_cases h : x.val + 1 < modulus
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl
theorem quotient_result (x y : U64) :
    graph quotient (pair x.val y.val) =
      some (if y.val = 0 then .division else .value (x.val / y.val)) := by
  change Option.bind (Option.bind (Option.bind
    (continueWith _ _ 2 _ (if y.val = 0 then .error .zeroDivisor else .ok (x.val / y.val))) _) _) _ = _
  by_cases h : y.val = 0
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

theorem shifted_result (x y : U64) :
    graph shifted (pair x.val y.val) =
      some (if y.val < 64 then .value (((x.val <<< y.val) % modulus) ^^^ x.val) else .shift) := by
  change Option.bind (Option.bind (Option.bind
    (continueWith _ _ 2 _
      (if y.val < 64 then .ok ((x.val <<< y.val) % modulus) else .error .shift)) _) _) _ = _
  by_cases h : y.val < 64
  · rw [ite_eq_left h, ite_eq_left h]
    have small := Nat.xor_lt_two_pow (Nat.mod_lt (x.val <<< y.val) (show 0 < 2^64 by decide)) x.isLt
    exact congrArg (fun n => some (Answer.value n)) (Nat.mod_eq_of_lt small)
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

private def dispatchOn (f : Frame) (n : Nat) : Option State :=
  match n with
  | 0 => some (.live 3 f)
  | 1 => some (.live 2 f)
  | _ + 2 => none

theorem maximum_result (x y : U64) :
    graph maximum (pair x.val y.val) = some (.value (if x.val > y.val then x.val else y.val)) := by
  change Option.bind (Option.bind
    (dispatchOn _ (if decide (x.val > y.val) then 1 else 0)) _) _ = _
  by_cases h : x.val > y.val <;> simp only [decide_eq_true_eq, h, ↓reduceIte] <;> rfl

theorem slice_result (xs : Slice) (i : U64) (outside : Nat) :
    graph sliceRead (array xs i outside) =
      some (if h : i.val < xs.size then .value (xs.read ⟨i.val, h⟩).val else .bounds) := by
  change Option.bind (Option.bind (Option.bind
    (finish _ _ (if decide (i.val < xs.size) && true then .ok _ else .error _)) _) _) _ = _
  by_cases h : i.val < xs.size
  · rw [ite_eq_left (by simp [h]), dite_eq_left h]
    change some (Answer.value
      (if ok : i.val < xs.size then (xs.read ⟨i.val, ok⟩).val else outside)) = _
    rw [dite_eq_left h]
  · rw [ite_eq_right (by simp [h]), dite_eq_right h]
    rfl

end Blood.Compiler.Sample
