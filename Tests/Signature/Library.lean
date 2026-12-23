import Tests.Signature.Compare
import Blood.Compiler.Signature.Code.Library

namespace Blood.Compiler.Signature.Tests
open Surface.Tests Code
open Overlap (Key)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open Code (Call Calls)
open Prove.Source.Typed.Function (checked_eq)

/-- One layer of the acyclic call graph, interpreting all bodies
against the preceding layer. Unimplemented dependencies fail. -/
def layer (inner : Calls) : Calls
  | _, _, .stepsEq => stepsEq.checked (excerpt source 3 7) (meaning eqStep inner)
  | _, _, .starts => starts.checked (excerpt ceiling 3 7) (meaning eqStep inner)
  | _, _, .compareN => compareN.checked (excerpt source 9 20) (meaning eqStep inner)
  | _, _, .stepsCmp => stepsCmp.checked (excerpt source 22 29) (meaning eqStep inner)
  | _, _, .prefixEq => prefixEq.checked (excerpt source 31 33) (meaning eqStep inner)
  | _, _, .prefixBefore => prefixBefore.checked (excerpt source 35 42) (meaning eqStep inner)
  | _, _, .covers => covers.checked (excerpt source 45 49) (meaning eqStep inner)
  | _, _, .before => before.checked (excerpt source 52 60) (meaning eqStep inner)
  | _, _, .pathCmp => pathCmp.checked (excerpt source 62 65) (meaning eqStep inner)
  | _, _, .pathEq => pathEq.checked (excerpt source 67 69) (meaning eqStep inner)
  | _, _, .subsumes => subsumes.checked (excerpt source 241 246) (meaning eqStep inner)
  | _, _, .lower => fun _ => none
  | _, _, .lowerPrefix => fun _ => none
  | _, _, .atPos => fun _ => none

theorem checked_leaves (inner : Calls) : Leaves (layer inner) := by
  constructor
  · intro xs ys
    rw [layer, checked_eq (fn := stepsEq) stepsEq_source]
    exact run_eq _ eqStep_ok _ _
  · intro xs ys
    rw [layer, checked_eq (fn := starts) starts_source]
    exact run_starts _ eqStep_ok _ _
  · unfold Compares
    intro xs ys n
    change compareN.checked (excerpt source 9 20) (meaning eqStep inner) (xs, ys, n, ()) = _
    rw [checked_eq (fn := compareN) compareN_source]
    exact run_compare _ _ _ _ _
  · intro a b
    rw [layer, checked_eq (fn := covers) covers_source]
    exact run_covers _ eqStep_ok _ _

theorem checked_comparisons {inner : Calls} (lower : Leaves inner) :
    Comparisons (layer inner) := by
  refine ⟨checked_leaves _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro xs ys
    rw [layer, checked_eq (fn := stepsCmp) stepsCmp_source]
    exact run_steps_cmp eqStep lower.cmp _ _
  · intro xs ys n
    rw [layer, checked_eq (fn := prefixEq) prefixEq_source]
    exact run_prefix_eq eqStep lower.starts _ _ _
  · intro xs ys n len
    rw [layer, checked_eq (fn := prefixBefore) prefixBefore_source]
    exact run_prefix_before eqStep lower.cmp _ _ len
  · intro a b
    rw [layer, checked_eq (fn := before) before_source]
    exact run_before eqStep lower.cmp _ _
  · intro a b
    rw [layer, checked_eq (fn := pathEq) pathEq_source]
    exact run_path_eq eqStep lower.eqSteps _ _
  · intro m a b
    rw [layer, checked_eq (fn := subsumes) subsumes_source]
    exact run_subsumes _ _ lower.covers _ _ _

theorem checked_order {inner : Calls} (lower : Comparisons inner) : Ordered (layer inner) := by
  refine ⟨checked_comparisons lower.toLeaves, ?_⟩
  intro a b
  rw [layer, checked_eq (fn := pathCmp) pathCmp_source]
  exact run_path_cmp _ lower.stepsCmp _ _

/-- The longest call chain is pathCmp → stepsCmp → compareN. -/
def comparisons : Calls := layer (layer (layer Code.empty))

theorem comparison_library : Ordered comparisons :=
  checked_order (checked_comparisons (checked_leaves Code.empty))

/-- The independent source comparator, path equality and strict
boolean test give compatible answers on every pair. -/
theorem consistent_order (a b : ParamPath) :
    comparisons .before (a, b, ()) =
      (comparisons .pathCmp (a, b, ())).map (fun x => decide (x = .lt)) ∧
    comparisons .pathEq (a, b, ()) =
      (comparisons .pathCmp (a, b, ())).map (fun x => decide (x = .eq)) :=
  comparison_library.consistent a b

end Blood.Compiler.Signature.Tests
