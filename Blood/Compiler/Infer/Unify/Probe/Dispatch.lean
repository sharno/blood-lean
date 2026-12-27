import Blood.Compiler.Infer.Unify.Probe.Children

namespace Blood.Compiler.Infer.Unify.Probe
open Occurs (State)
open Unify.Source (Kind Scope read dest seen)
open Prove.Source.Typed.Control (Query Guard)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable (lib : Library) (f : Frame) (use : Bool) (s : State) (m : Memo)

private theorem named_test (p q : Types.Path) (xs ys : List Nat) (a : Ty) :
    namedGuard.eval (runtime lib).toMeaning
      (p, xs, f.charged a (.named q.slots q.forwarded ys) use s m) =
      (if sameNominal f.goal.sigs p q then some (some (q, ys, ())) else some none) := by
  simp [namedGuard, Guard.eval, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval,
    runtime, Source.meaning, Source.make, Source.select, Prove.Source.Typed.prepend, Source.read,
    Prove.Source.resolve, Prove.Source.Ref.get, Frame.charged, Frame.loaded, Frame.stripped, initial]

theorem named_run (p : List Nat) (a : Bool) (xs q : List Nat) (b : Bool) (ys : List Nat) :
    Agrees lib f use s m (.named p a xs) (.named q b ys) := by
  let base := f.charged (.named p a xs) (.named q b ys) use
  unfold Agrees
  change selected (Δ := [("p1", .path), ("a1", .ids)]) lib (base s m) (⟨p, a⟩, xs, ()) named = _
  rw [selected, named, Query.run, choose]
  erw [named_test lib f use s m ⟨p, a⟩ ⟨q, b⟩ xs ys (.named p a xs)]
  by_cases same : sameNominal f.goal.sigs ⟨p, a⟩ ⟨q, b⟩ = true
  · rw [ite_eq_left same, ite_eq_left same]
    exact applied (Δ := [("p1", .path), ("a1", .ids)]) (Ξ := [("p2", .path), ("a2", .ids)]) lib
      (⟨p, a⟩, xs, ()) (⟨q, b⟩, ys, ()) base s m
      (.invoke dest (read "types") (read "sigs") seen (.list (read "a1") (read "a2")) (read "below"))
      (lib.list s f.goal.nodes f.goal.sigs m xs ys f.below) rfl
  · rw [ite_eq_right same, ite_eq_right same]
    rfl

private theorem variant_test (p q : Types.Path) (i j : Nat) (a : Ty) :
    variantGuard.eval (runtime lib).toMeaning
      (p, i, f.charged a (.variant q.slots q.forwarded j) use s m) =
      (if decide (i = j) && sameNominal f.goal.sigs p q then some (some (q, j, ())) else some none) := by
  simp [variantGuard, Guard.eval, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval,
    runtime, Source.meaning, Source.make, Source.select, Prove.Source.Typed.prepend, Source.read,
    Prove.Source.resolve, Prove.Source.Ref.get, Frame.charged, Frame.loaded, Frame.stripped, initial]
  by_cases eq : i = j <;> simp [eq]

theorem variant_run (p : List Nat) (a : Bool) (i : Nat) (q : List Nat) (b : Bool) (j : Nat) :
    Agrees lib f use s m (.variant p a i) (.variant q b j) := by
  let base := f.charged (.variant p a i) (.variant q b j) use
  unfold Agrees
  change selected (Δ := [("p1", .path), ("v1", .word)]) lib (base s m) (⟨p, a⟩, i, ()) variant = _
  rw [selected, variant, Query.run, choose]
  erw [variant_test lib f use s m ⟨p, a⟩ ⟨q, b⟩ i j (.variant p a i)]
  cases (decide (i = j) && sameNominal f.goal.sigs ⟨p, a⟩ ⟨q, b⟩) <;> rfl

private theorem fallback (a b : Ty) :
    selected (Δ := []) lib (f.charged a b use s m) ()
      (.term (.two .nodeEq (read "na") (read "nb"))) =
      encode (f.charged a b use) (perform lib f.goal f.below s m (.answer (decide (a = b)))) := by
  rfl

/-- Exhaust all 19 left tags. Each of the eight explicit alternatives
then checks the corresponding right tag. -/
theorem dispatch_eq (a b : Ty) : Agrees lib f use s m a b := by
  cases a
  case unit => exact fallback lib f use s m .unit b
  case never => exact fallback lib f use s m .never b
  case bool => exact fallback lib f use s m .bool b
  case int h n => exact fallback lib f use s m (.int h n) b
  case float n => exact fallback lib f use s m (.float n) b
  case text => exact fallback lib f use s m .text b
  case param i => exact fallback lib f use s m (.param i) b
  case infer i => exact fallback lib f use s m (.infer i) b
  case view x => exact fallback lib f use s m (.view x) b
  case fn ps r => exact fallback lib f use s m (.fn ps r) b
  case closure ps r h => exact fallback lib f use s m (.closure ps r h) b
  all_goals cases b <;> try rfl
  case named.named => exact named_run ..
  case variant.variant => exact variant_run ..
  case slice.slice => exact (unary_run ..).1
  case buf.buf => exact (unary_run ..).2.1
  case mut.mut => exact (unary_run ..).2.2
  case array.array => exact array_run ..
  case simd.simd => exact simd_run ..
  case tuple.tuple => exact tuple_run ..

end Blood.Compiler.Infer.Unify.Probe
