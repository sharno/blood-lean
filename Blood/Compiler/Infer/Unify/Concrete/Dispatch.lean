import Blood.Compiler.Infer.Unify.Concrete.Children
import Blood.Compiler.Infer.Unify.Concrete.Names
import Blood.Compiler.Infer.Unify.Concrete.Signatures

namespace Blood.Compiler.Infer.Unify.Concrete
open Occurs (State)
open Unify.Vector (encode Params)
open Unify.Source (Kind Scope)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable (lib : Library) (g : Goal) (s : State) (m : Memo)

/-- The source wildcard compares the entire node, including every
integer attribute, parameter ordinal and inference variable ID. -/
theorem fallback_run (a b : Ty) :
    selected (Δ := []) lib (frame g a b s m) () fallback =
      encode (frame g a b) (perform lib g s m (if a = b then .accept else .reject)) := by
  have test : Prove.Source.Typed.Term.eval (runtime lib).toMeaning
      (.one .neg (.two .nodeEq (Source.read "na") (Source.read "nb"))) (frame g a b s m) =
      some (!decide (a = b)) := rfl
  rw [selected, fallback, Fallible.run]
  erw [test]
  by_cases h : a = b
  · rw [decide_eq_true h, ite_eq_left h]
    rfl
  · rw [decide_eq_false h, ite_eq_right h]
    rfl

/-- Complete 19 by 19 coverage of both node arguments. Mismatched
constructors with an explicit left arm fail their right pattern. -/
theorem dispatch_eq (a b : Ty) : Agrees lib g s m a b := by
  cases a
  case unit => exact fallback_run lib g s m .unit b
  case never => exact fallback_run lib g s m .never b
  case bool => exact fallback_run lib g s m .bool b
  case int f n => exact fallback_run lib g s m (.int f n) b
  case float n => exact fallback_run lib g s m (.float n) b
  case text => exact fallback_run lib g s m .text b
  case param i => exact fallback_run lib g s m (.param i) b
  case infer i => exact fallback_run lib g s m (.infer i) b
  all_goals cases b <;> try rfl
  case named.named => exact named_run ..
  case variant.variant => exact variant_run ..
  case slice.slice => exact (unary_run ..).1
  case buf.buf => exact (unary_run ..).2.1
  case mut.mut => exact (unary_run ..).2.2
  case view.view => exact view_run ..
  case array.array => exact array_run ..
  case simd.simd => exact simd_run ..
  case tuple.tuple => exact tuple_run ..
  case fn.fn => exact function_run ..
  case closure.closure => exact closure_run ..

end Blood.Compiler.Infer.Unify.Concrete
