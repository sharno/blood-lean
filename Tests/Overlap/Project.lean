import Tests.Overlap.Equality
import Blood.Compiler.Overlap.Source.Project

namespace Blood.Compiler.Overlap.Tests
open Blood.Surface.Tests
open Blood.Compiler.Overlap.Source

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

theorem cfg_step_source : cfgStep.reader (excerpt source 60 68) = some cfgStep.erase := by
  decide +kernel

theorem bir_step_source : birStep.reader (excerpt source 89 97) = some birStep.erase := by
  decide +kernel

theorem hole_eq_source : holeEq.reader (excerpt source 109 109) = some holeEq.erase := by
  decide +kernel

theorem bir_hole_source : birHoleStep.reader (excerpt source 113 119) = some birHoleStep.erase := by
  decide +kernel

theorem cfg_hole_source : cfgHoleStep.reader (excerpt source 123 129) = some cfgHoleStep.erase := by
  decide +kernel

private def projectText : Side → String
  | .cfg => excerpt source 60 68
  | .bir => excerpt source 89 97

/-- Each import used in subsequent checks is itself an execution of a
matched source file. Unused function slots remain partial. -/
def checkedLeaves : Imports :=
  { empty with
    eq := fun x y => Source.equality.checked (excerpt facts 10 20) (meaning empty) (x, y, ())
    split := fun x y => splitStep.checked (excerpt source 35 41) (meaning empty) (x, y, ())
    project := fun s x =>
      (projectStep s).checked (projectText s) (meaning empty) (x, ()) }

theorem checked_leaves : checkedLeaves = leaves := by
  have h (s : Side) :
      (projectStep s).reader (projectText s) = some (projectStep s).erase := by
    cases s
    · exact cfg_step_source
    · exact bir_step_source
  unfold checkedLeaves
  simp only [Prove.Source.Typed.Function.checked_eq eq_source,
    Prove.Source.Typed.Function.checked_eq split_source, Prove.Source.Typed.Function.checked_eq (h _)]
  rfl

/-- Read the hole comparison itself, using the checked Eq instance. -/
def equalHoles (a b : Hole) :=
  holeEq.checked (excerpt source 109 109) (meaning checkedLeaves) (a, b, ())

/-- A checked CFG projection. -/
def cfgEntry (a : CfgStep) :=
  cfgHoleStep.checked (excerpt source 123 129) (meaning checkedLeaves) (a, ())

/-- A checked BIR projection. -/
def birEntry (p : Bir) :=
  birHoleStep.checked (excerpt source 113 119) (meaning checkedLeaves) (p, ())

theorem equal_holes (a b : Hole) : equalHoles a b = some (decide (a = b)) := by
  rw [equalHoles, checked_leaves, Prove.Source.Typed.Function.checked_eq hole_eq_source]
  exact holeEq_correct a b

theorem cfg_entry (x : CfgStep) : cfgEntry x = some (cfgHole x) := by
  rw [cfgEntry, checked_leaves, Prove.Source.Typed.Function.checked_eq cfg_hole_source]
  exact cfgHole_correct x

theorem bir_entry (p : Bir) : birEntry p = some (birHole p) := by
  rw [birEntry, checked_leaves, Prove.Source.Typed.Function.checked_eq bir_hole_source]
  exact birHole_correct p

/-- Compare exact holes using the checked helper bodies on both sides.
Types, bounds evidence, and mutability metadata may differ. -/
theorem holes_across_lowering {rename : Temp → UInt32} {a b : CfgStep} {p q : Bir}
    (left : Lowers rename a p) (right : Lowers rename b q)
    (faithful : ∀ x y, rename x = rename y → x = y) :
    (do equalHoles (← cfgEntry a) (← cfgEntry b)) = some (decide (a = b)) ∧
    (do equalHoles (← birEntry p) (← birEntry q)) = some (decide (a = b)) := by
  simp [cfg_entry, bir_entry, equal_holes, cfgHole_injective, left.hole_iff right faithful]

end Blood.Compiler.Overlap.Tests
