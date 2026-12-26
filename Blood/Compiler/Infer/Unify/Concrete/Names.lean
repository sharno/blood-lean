import Blood.Compiler.Infer.Unify.Concrete.Frame

namespace Blood.Compiler.Infer.Unify.Concrete
open Occurs (State)
open Unify.Vector (encode Params)
open Unify.Source (Kind Scope)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable (lib : Library) (g : Goal) (s : State) (m : Memo)

private theorem named_test (p q : Types.Path) (xs ys : List Nat) (a : Ty) :
    namedGuard.eval (runtime lib).toMeaning
      (p, xs, frame g a (.named q.slots q.forwarded ys) s m) =
      (if xs.length = ys.length then
        if sameNominal g.sigs p q then some (some (q, ys, ())) else some none
      else some none) := by
  simp [namedGuard, Prove.Source.Typed.Control.Guard.eval, Prove.Source.Typed.Term.eval,
    Prove.Source.Typed.Actuals.eval, runtime, Source.meaning, Source.make, Source.select,
    Prove.Source.Typed.prepend, Source.read, Prove.Source.resolve, Prove.Source.Ref.get, frame, initial]
  split <;> rfl

theorem named_run (p : List Nat) (f : Bool) (xs q : List Nat) (k : Bool) (ys : List Nat) :
    Agrees lib g s m (.named p f xs) (.named q k ys) := by
  let base := frame g (.named p f xs) (.named q k ys)
  unfold Agrees
  change selected (Δ := [("p1", .path), ("a1", .ids)]) lib (base s m)
    (⟨p, f⟩, xs, ()) named = _
  rw [selected, named, Fallible.run, choose]
  erw [named_test lib g s m ⟨p, f⟩ ⟨q, k⟩ xs ys (.named p f xs)]
  by_cases lengths : xs.length = ys.length
  · rw [ite_eq_left lengths, dite_eq_left lengths]
    by_cases names : sameNominal g.sigs ⟨p, f⟩ ⟨q, k⟩ = true
    · rw [ite_eq_left names, ite_eq_left names]
      exact applied (Δ := [("p1", .path), ("a1", .ids)]) (Ξ := [("p2", .path), ("a2", .ids)])
        lib (⟨p, f⟩, xs, ()) (⟨q, k⟩, ys, ()) base s m
        (.invoke Source.dest (Source.read "types") (Source.read "sigs") Source.seen
          (.list (Source.read "a1") (Source.read "a2") (.lit .exactRel)))
        (lib.list s g.nodes g.sigs m xs ys .exact) rfl
    · rw [ite_eq_right names, ite_eq_right names]
      rfl
  · rw [ite_eq_right lengths, dite_eq_right lengths]
    rfl

private theorem variant_test (p q : Types.Path) (i j : Nat) (a : Ty) :
    variantGuard.eval (runtime lib).toMeaning
      (p, i, frame g a (.variant q.slots q.forwarded j) s m) =
      (if decide (i = j) && sameNominal g.sigs p q then some (some (q, j, ())) else some none) := by
  simp [variantGuard, Prove.Source.Typed.Control.Guard.eval, Prove.Source.Typed.Term.eval,
    Prove.Source.Typed.Actuals.eval, runtime, Source.meaning, Source.make, Source.select,
    Prove.Source.Typed.prepend, Source.read, Prove.Source.resolve, Prove.Source.Ref.get, frame, initial]
  by_cases h : i = j <;> simp [h]

theorem variant_run (p : List Nat) (f : Bool) (i : Nat) (q : List Nat) (k : Bool) (j : Nat) :
    Agrees lib g s m (.variant p f i) (.variant q k j) := by
  let base := frame g (.variant p f i) (.variant q k j)
  unfold Agrees
  change selected (Δ := [("p1", .path), ("v1", .word)]) lib (base s m)
    (⟨p, f⟩, i, ()) variant = _
  rw [selected, variant, Fallible.run, choose]
  erw [variant_test lib g s m ⟨p, f⟩ ⟨q, k⟩ i j (.variant p f i)]
  by_cases same : (decide (i = j) && sameNominal g.sigs ⟨p, f⟩ ⟨q, k⟩) = true
  · rw [ite_eq_left same, ite_eq_left same]
    rfl
  · rw [ite_eq_right same, ite_eq_right same]
    rfl

end Blood.Compiler.Infer.Unify.Concrete
