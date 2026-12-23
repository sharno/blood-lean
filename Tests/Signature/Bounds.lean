import Tests.Signature.Search
import Blood.Compiler.Signature.Code.Lower
import Blood.Compiler.Signature.Search.Total

namespace Blood.Compiler.Signature.Tests
open Surface.Tests Code
open Prove.Source (Environment)
open Overlap (Key)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The new layer calls both source-checked binary searches. An
unavailable position query is supplied separately for its callers. -/
def lookups (atPosition : Environment Code.Value positioned → Option Bool) : Calls
  | _, _, .lower =>
    lower.checked (excerpt source 72 80) (runtime eqStep comparisons) 64
  | _, _, .lowerPrefix =>
    lowerPrefix.checked (excerpt source 83 92) (runtime eqStep comparisons) 64
  | _, _, .atPos => atPosition
  | _, _, .stepsEq => comparisons .stepsEq
  | _, _, .starts => comparisons .starts
  | _, _, .compareN => comparisons .compareN
  | _, _, .stepsCmp => comparisons .stepsCmp
  | _, _, .prefixEq => comparisons .prefixEq
  | _, _, .prefixBefore => comparisons .prefixBefore
  | _, _, .covers => comparisons .covers
  | _, _, .before => comparisons .before
  | _, _, .pathCmp => comparisons .pathCmp
  | _, _, .pathEq => comparisons .pathEq
  | _, _, .subsumes => comparisons .subsumes

variable (atPosition : Environment Code.Value positioned → Option Bool)

theorem lookup_order : Ordered (lookups atPosition) := by
  have h := comparison_library
  exact ⟨⟨⟨h.eqSteps, h.starts, h.cmp, h.covers⟩, h.stepsCmp, h.prefixEq, h.prefixBefore,
    h.before, h.pathEq, h.subsumes⟩, h.pathCmp⟩

theorem lookup_library : Bounds (lookups atPosition) := by
  constructor
  · intro ps p cap
    rw [lookups, Prove.Source.Typed.Control.Routine.checked_eq (fn := lower) lower_source]
    exact run_lower comparison_library.toComparisons cap p
  · intro ps hi input steps n cap within bound
    rw [lookups, Prove.Source.Typed.Control.Routine.checked_eq (fn := lowerPrefix) lowerPrefix_source]
    exact run_lowerPrefix comparison_library.toComparisons cap within input steps n bound

variable {ps : List ParamPath}

/-- No ordering assumption is needed for termination within 64
iterations, including bounds on both unsigned midpoint updates. -/
theorem lower_terminates (cap : ps.length < 2^64) (p : ParamPath) :
    ∃ pos, lookups atPosition .lower (ps, p, ()) = some pos ∧ pos ≤ ps.length := by
  rw [(lookup_library atPosition).lower ps p cap]
  exact Search.restricted_total p cap (Nat.le_refl _)

/-- On a sorted table the result is exactly the first insertion
position, even when several entries equal the key. -/
theorem first_position (sorted : ps.Pairwise Le) (cap : ps.length < 2^64) (p : ParamPath) :
    ∃ pos, lookups atPosition .lower (ps, p, ()) = some pos ∧ Search.Cut ps p pos := by
  rw [(lookup_library atPosition).lower ps p cap]
  exact Search.lower_exact sorted cap p

/-- Execute the parsed source, including the real lower-bound and path-equality calls. -/
def membership (ps : List ParamPath) (p : ParamPath) :=
  Code.contains.checked (excerpt source 132 135) (meaning eqStep (lookups (fun _ => none)))
    (ps, p, ())

theorem membership_exact (sorted : ps.Pairwise Le) (cap : ps.length < 2^64) (p : ParamPath) :
    membership ps p = some (decide (p ∈ ps)) := by
  rw [membership, Prove.Source.Typed.Function.checked_eq (fn := Code.contains) contains_source,
    run_contains (lookup_order _).toComparisons (lookup_library _) cap]
  exact Search.contains_exact sorted cap p

end Blood.Compiler.Signature.Tests
