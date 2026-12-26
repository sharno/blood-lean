import Blood.Compiler.Infer.Unify.Concrete.Frame

namespace Blood.Compiler.Infer.Unify.Concrete
open Occurs (State)
open Unify.Vector (encode Params)
open Unify.Source (Kind Scope)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable (lib : Library) (g : Goal) (s : State) (m : Memo)

theorem unary_run (x y : Nat) :
    Agrees lib g s m (.slice x) (.slice y) ∧ Agrees lib g s m (.buf x) (.buf y) ∧
    Agrees lib g s m (.mut x) (.mut y) := by
  have call (a b : Ty) := applied (Δ := [("e1", .ty)]) (Ξ := [("e2", .ty)]) lib
    (⟨x⟩, ()) (⟨y⟩, ()) (frame g a b) s m
    (.invoke Source.dest (Source.read "types") (Source.read "sigs") Source.seen
      (.child (Source.read "e1") (Source.read "e2") (.lit .exactRel)))
    (lib.child s m (g.atPair ⟨⟨x⟩, ⟨y⟩⟩ .exact)) rfl
  exact ⟨call (.slice x) (.slice y), call (.buf x) (.buf y), call (.mut x) (.mut y)⟩

theorem view_run (x y : Nat) : Agrees lib g s m (.view x) (.view y) := by
  exact applied (Δ := [("e1", .ty)]) (Ξ := [("e2", .ty)]) lib
    (⟨x⟩, ()) (⟨y⟩, ()) (frame g (.view x) (.view y)) s m
    (.invoke Source.dest (Source.read "types") (Source.read "sigs") Source.seen
      (.child (Source.read "e1") (Source.read "e2") (Source.read "rel")))
    (lib.child s m (g.atPair ⟨⟨x⟩, ⟨y⟩⟩ g.rel)) rfl

theorem array_run (l x n y : Nat) : Agrees lib g s m (.array l x) (.array n y) := by
  let base := frame g (.array l x) (.array n y)
  have test : arrayGuard.eval (runtime lib).toMeaning (l, ⟨x⟩, base s m) =
      (if decide (l = n) then some (some (n, ⟨y⟩, ())) else some none) := rfl
  unfold Agrees
  change selected (Δ := [("l1", .word), ("e1", .ty)]) lib (base s m) (l, ⟨x⟩, ()) array = _
  rw [selected, array, Fallible.run, choose]
  erw [test]
  by_cases h : l = n
  · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
    exact applied (Δ := [("l1", .word), ("e1", .ty)]) (Ξ := [("l2", .word), ("e2", .ty)]) lib
      (l, ⟨x⟩, ()) (n, ⟨y⟩, ()) base s m
      (.invoke Source.dest (Source.read "types") (Source.read "sigs") Source.seen
        (.child (Source.read "e1") (Source.read "e2") (.lit .exactRel)))
      (lib.child s m (g.atPair ⟨⟨x⟩, ⟨y⟩⟩ .exact)) rfl
  · rw [decide_eq_false h, ite_eq_right (by decide), ite_eq_right h]
    rfl

theorem simd_run (x l y n : Nat) : Agrees lib g s m (.simd x l) (.simd y n) := by
  let base := frame g (.simd x l) (.simd y n)
  have test : simdGuard.eval (runtime lib).toMeaning (⟨x⟩, l, base s m) =
      (if decide (l = n) then some (some (⟨y⟩, n, ())) else some none) := rfl
  unfold Agrees
  change selected (Δ := [("l1", .ty), ("w1", .word)]) lib (base s m) (⟨x⟩, l, ()) simd = _
  rw [selected, simd, Fallible.run, choose]
  erw [test]
  by_cases h : l = n
  · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
    exact applied (Δ := [("l1", .ty), ("w1", .word)]) (Ξ := [("l2", .ty), ("w2", .word)]) lib
      (⟨x⟩, l, ()) (⟨y⟩, n, ()) base s m
      (.invoke Source.dest (Source.read "types") (Source.read "sigs") Source.seen
        (.child (Source.read "l1") (Source.read "l2") (.lit .exactRel)))
      (lib.child s m (g.atPair ⟨⟨x⟩, ⟨y⟩⟩ .exact)) rfl
  · rw [decide_eq_false h, ite_eq_right (by decide), ite_eq_right h]
    rfl

theorem tuple_run (xs ys : List Nat) : Agrees lib g s m (.tuple xs) (.tuple ys) := by
  let base := frame g (.tuple xs) (.tuple ys)
  have test : tupleGuard.eval (runtime lib).toMeaning (xs, base s m) =
      (if decide (xs.length = ys.length) then some (some (ys, ())) else some none) := rfl
  unfold Agrees
  change selected (Δ := [("x1", .ids)]) lib (base s m) (xs, ()) tuple = _
  rw [selected, tuple, Fallible.run, choose]
  erw [test]
  by_cases h : xs.length = ys.length
  · rw [decide_eq_true h, ite_eq_left rfl, dite_eq_left h]
    exact applied (Δ := [("x1", .ids)]) (Ξ := [("x2", .ids)]) lib
      (xs, ()) (ys, ()) base s m
      (.invoke Source.dest (Source.read "types") (Source.read "sigs") Source.seen
        (.list (Source.read "x1") (Source.read "x2") (.lit .exactRel)))
      (lib.list s g.nodes g.sigs m xs ys .exact) rfl
  · rw [decide_eq_false h, ite_eq_right (by decide), dite_eq_right h]
    rfl

end Blood.Compiler.Infer.Unify.Concrete
