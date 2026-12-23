import Tests.Signature.Position
import Tests.Signature.Lookup
import Blood.Compiler.Signature.Code.Position

namespace Blood.Compiler.Signature.Tests
open Surface.Tests Code
open Overlap (Key)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open Prove.Source (Environment)

/-- Bind the source routine to the certified binary search library.
The length-dependent budget follows the termination proof. -/
def checkedPosition (args : Environment Code.Value positioned) : Option Bool :=
  Code.atPos.checked (excerpt source 95 125) (runtime eqStep (lookups (fun _ => none)))
    (args.2.1.steps.length + 1) args

/-- Public signature queries up to the level of sg_path_subsumed_at. -/
def queries : Calls := lookups checkedPosition

theorem positions : Positions queries := by
  intro ps p pos m cap fits within
  change checkedPosition _ = _
  rw [checkedPosition, Prove.Source.Typed.Control.Routine.checked_eq (fn := Code.atPos) atPos_source]
  exact run_atPos eqStep_ok (lookup_order _).toComparisons (lookup_library _) cap fits within m

/-- All dependencies of this entry point are linked to checked source bodies. -/
def lookup (m : Mode) (ps : List ParamPath) (p : ParamPath) :=
  Code.subsumed.checked (excerpt source 127 130) (meaning eqStep queries) (ps, p, throughFlag m, ())

variable {m : Mode} {ps : List ParamPath} {p : ParamPath} {pos : Nat}

/-- No ordering assumption for simulation, and no restriction on
the number of distinct handles or the nesting of projections. -/
theorem lookup_eq (cap : ps.length < 2^64) (fits : p.steps.length < 2^64) :
    lookup m ps p = Search.subsumed m ps p := by
  rw [lookup, Prove.Source.Typed.Function.checked_eq (fn := Code.subsumed) subsumed_source]
  exact run_subsumed (lookup_library _) positions cap fits _

theorem position_exact (can : Canonical m ps) (cap : ps.length < 2^64)
    (fits : p.steps.length < 2^64) (cut : Search.Cut ps p pos) :
    queries .atPos (entry ps p pos (throughFlag m)) = some (decide (Includes m ps p)) := by
  exact Eq.trans (positions ps p pos m cap fits cut.within) (Search.atPosition_exact can cap cut)

/-- Extensional correctness, including the two early hits and the
potentially repeated binary searches in through mode. -/
theorem lookup_exact (can : Canonical m ps) (cap : ps.length < 2^64)
    (fits : p.steps.length < 2^64) :
    lookup m ps p = some (decide (Includes m ps p)) := by
  rw [lookup_eq cap fits]
  exact Search.exact_search can cap p

/-- Termination is unconditional on physical vectors, even before a
proof of canonicality is available. -/
theorem lookup_returns (m : Mode) (cap : ps.length < 2^64) (fits : p.steps.length < 2^64) :
    ∃ answer, lookup m ps p = some answer := by
  obtain ⟨pos, found, within⟩ := Search.restricted_total p cap (Nat.le_refl _)
  rw [lookup_eq cap fits, Search.subsumed, Search.lower, found]
  have h := run_position eqStep_ok (lookup_order _).toComparisons
    (lookup_library checkedPosition) cap fits within m
  obtain ⟨answer, _, done, _⟩ := h
  exact ⟨_, done⟩

/-- Apply both interpreted queries to every row exported by the compiler,
including all physically sized keys absent from the table. -/
theorem graph_lookup {b : Body} (mem : b ∈ graphs) {k : Effect} (row : ps ∈ b.table k)
    (fits : p.steps.length < 2^64) :
    membership ps p = some (decide (p ∈ ps)) ∧
      lookup (mode k) ps p = some (decide (Includes (mode k) ps p)) := by
  have valid := (summaries mem k).1 ps row
  have width := Lookup.row_bound mem row
  exact ⟨membership_exact valid.sorted width _, lookup_exact valid width fits⟩

end Blood.Compiler.Signature.Tests
