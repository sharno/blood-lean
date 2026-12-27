import Blood.Compiler.Infer.Unify.Probe.Frame

namespace Blood.Compiler.Infer.Unify.Probe
open Occurs (State)
open Unify.Source (Kind Scope read dest seen)
open Prove.Source.Typed.Control (Query Guard)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable (lib : Library) (f : Frame) (use : Bool) (s : State) (m : Memo)

theorem unary_run (x y : Nat) :
    Agrees lib f use s m (.slice x) (.slice y) ∧ Agrees lib f use s m (.buf x) (.buf y) ∧
    Agrees lib f use s m (.mut x) (.mut y) := by
  have call (a b : Ty) := applied (Δ := [("e1", .ty)]) (Ξ := [("e2", .ty)]) lib
    (⟨x⟩, ()) (⟨y⟩, ()) (f.charged a b use) s m
    (.invoke dest (read "types") (read "sigs") seen (.child (read "e1") (read "e2")) (read "below"))
    (lib.child s f.goal.nodes f.goal.sigs m ⟨x⟩ ⟨y⟩ f.below) rfl
  exact ⟨call (.slice x) (.slice y), call (.buf x) (.buf y), call (.mut x) (.mut y)⟩

theorem tuple_run (xs ys : List Nat) : Agrees lib f use s m (.tuple xs) (.tuple ys) := by
  exact applied (Δ := [("x1", .ids)]) (Ξ := [("x2", .ids)]) lib
    (xs, ()) (ys, ()) (f.charged (.tuple xs) (.tuple ys) use) s m
    (.invoke dest (read "types") (read "sigs") seen (.list (read "x1") (read "x2")) (read "below"))
    (lib.list s f.goal.nodes f.goal.sigs m xs ys f.below) rfl

theorem array_run (l x k y : Nat) : Agrees lib f use s m (.array l x) (.array k y) := by
  let base := f.charged (.array l x) (.array k y) use
  have test : arrayGuard.eval (runtime lib).toMeaning (l, ⟨x⟩, base s m) =
      (if decide (l = k) then some (some (k, ⟨y⟩, ())) else some none) := rfl
  unfold Agrees
  change selected (Δ := [("l1", .word), ("e1", .ty)]) lib (base s m) (l, ⟨x⟩, ()) array = _
  rw [selected, array, Query.run, choose]
  erw [test]
  by_cases h : l = k
  · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
    exact applied (Δ := [("l1", .word), ("e1", .ty)]) (Ξ := [("l2", .word), ("e2", .ty)]) lib
      (l, ⟨x⟩, ()) (k, ⟨y⟩, ()) base s m
      (.invoke dest (read "types") (read "sigs") seen (.child (read "e1") (read "e2")) (read "below"))
      (lib.child s f.goal.nodes f.goal.sigs m ⟨x⟩ ⟨y⟩ f.below) rfl
  · rw [decide_eq_false h, ite_eq_right (by decide), ite_eq_right h]
    rfl

theorem simd_run (x l y k : Nat) : Agrees lib f use s m (.simd x l) (.simd y k) := by
  let base := f.charged (.simd x l) (.simd y k) use
  have test : simdGuard.eval (runtime lib).toMeaning (⟨x⟩, l, base s m) =
      (if decide (l = k) then some (some (⟨y⟩, k, ())) else some none) := rfl
  unfold Agrees
  change selected (Δ := [("l1", .ty), ("w1", .word)]) lib (base s m) (⟨x⟩, l, ()) simd = _
  rw [selected, simd, Query.run, choose]
  erw [test]
  by_cases h : l = k
  · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
    exact applied (Δ := [("l1", .ty), ("w1", .word)]) (Ξ := [("l2", .ty), ("w2", .word)]) lib
      (⟨x⟩, l, ()) (⟨y⟩, k, ()) base s m
      (.invoke dest (read "types") (read "sigs") seen (.child (read "l1") (read "l2")) (read "below"))
      (lib.child s f.goal.nodes f.goal.sigs m ⟨x⟩ ⟨y⟩ f.below) rfl
  · rw [decide_eq_false h, ite_eq_right (by decide), ite_eq_right h]
    rfl

end Blood.Compiler.Infer.Unify.Probe
