import Blood.Compiler.Infer.Unify.Concrete.Frame

namespace Blood.Compiler.Infer.Unify.Concrete
open Occurs (State)
open Unify.Vector (encode Params)
open Unify.Source (Kind Scope)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable (lib : Library) (g : Goal) (s : State) (m : Memo)

theorem function_run (ps : Params) (x : Nat) (qs : Params) (y : Nat) :
    Agrees lib g s m (.fn ps x) (.fn qs y) := by
  let base := frame g (.fn ps x) (.fn qs y)
  have test : functionGuard.eval (runtime lib).toMeaning (ps, ⟨x⟩, base s m) =
      (if decide (ps.map Prod.fst = qs.map Prod.fst) then some (some (qs, ⟨y⟩, ()))
       else some none) := rfl
  unfold Agrees
  change selected (Δ := [("ps", .params), ("r1", .ty)]) lib (base s m) (ps, ⟨x⟩, ()) function = _
  rw [selected, function, Fallible.run, choose]
  erw [test]
  by_cases h : ps.map Prod.fst = qs.map Prod.fst
  · rw [decide_eq_true h, ite_eq_left rfl, dite_eq_left h]
    exact applied_twice (Δ := [("ps", .params), ("r1", .ty)]) (Ξ := [("qs", .params), ("r2", .ty)])
      lib (ps, ⟨x⟩, ()) (qs, ⟨y⟩, ()) base s m
      (.invoke Source.dest (Source.read "types") (Source.read "sigs") Source.seen
        (.params (Source.read "ps") (Source.read "qs")))
      (.invoke Source.dest (Source.read "types") (Source.read "sigs") Source.seen
        (.child (Source.read "r1") (Source.read "r2") (.lit .exactRel)))
      (lib.params s g.nodes g.sigs m ps qs) (fun t n => lib.child t n (g.atPair ⟨⟨x⟩, ⟨y⟩⟩ .exact))
      rfl (fun _ _ => rfl)
  · rw [decide_eq_false h, ite_eq_right (by decide), dite_eq_right h]
    rfl

private theorem closure_test (ps : Params) (x : Nat) (f : Bool) (qs : Params) (y : Nat) (k : Bool)
    (a : Ty) :
    closureGuard.eval (runtime lib).toMeaning
      (ps, ⟨x⟩, f, frame g a (.closure qs y k) s m) =
      (if f = k then
        if ps.map Prod.fst = qs.map Prod.fst then some (some (qs, ⟨y⟩, k, ())) else some none
      else some none) := by
  simp [closureGuard, Prove.Source.Typed.Control.Guard.eval, Prove.Source.Typed.Term.eval,
    Prove.Source.Typed.Actuals.eval, runtime, Source.meaning, Source.make, Source.select,
    Prove.Source.Typed.prepend, Source.read, Prove.Source.resolve, Prove.Source.Ref.get, frame, initial]
  split <;> simp

theorem closure_run (ps : Params) (x : Nat) (f : Bool) (qs : Params) (y : Nat) (k : Bool) :
    Agrees lib g s m (.closure ps x f) (.closure qs y k) := by
  let base := frame g (.closure ps x f) (.closure qs y k)
  unfold Agrees
  change selected (Δ := [("ps", .params), ("r1", .ty), ("f1", .bool)]) lib (base s m)
    (ps, ⟨x⟩, f, ()) closure = _
  rw [selected, closure, Fallible.run, choose]
  erw [closure_test lib g s m ps x f qs y k (.closure ps x f)]
  by_cases same : f = k
  · rw [ite_eq_left same, ite_eq_left same]
    by_cases h : ps.map Prod.fst = qs.map Prod.fst
    · rw [ite_eq_left h, dite_eq_left h]
      exact applied_twice (Δ := [("ps", .params), ("r1", .ty), ("f1", .bool)])
        (Ξ := [("qs", .params), ("r2", .ty), ("f2", .bool)])
        lib (ps, ⟨x⟩, f, ()) (qs, ⟨y⟩, k, ()) base s m
        (.invoke Source.dest (Source.read "types") (Source.read "sigs") Source.seen
          (.params (Source.read "ps") (Source.read "qs")))
        (.invoke Source.dest (Source.read "types") (Source.read "sigs") Source.seen
          (.child (Source.read "r1") (Source.read "r2") (.lit .exactRel)))
        (lib.params s g.nodes g.sigs m ps qs) (fun t n => lib.child t n (g.atPair ⟨⟨x⟩, ⟨y⟩⟩ .exact))
        rfl (fun _ _ => rfl)
    · rw [ite_eq_right h, dite_eq_right h]
      rfl
  · rw [ite_eq_right same, ite_eq_right same]
    rfl

end Blood.Compiler.Infer.Unify.Concrete
