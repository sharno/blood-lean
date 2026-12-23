import Tests.Overlap.Project
import Blood.Compiler.Overlap.Source.Routines

namespace Blood.Compiler.Overlap.Tests
open Blood.Surface.Tests
open Blood.Compiler.Overlap.Source

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- The reference returns a four-way verdict. -/
def referenceText := excerpt source 44 52

/-- The two intermediate representations use separate declarations. -/
def scanText : Side → String
  | .cfg => excerpt source 72 81
  | .bir => excerpt source 133 142

/-- Root-aware alias checks. -/
def placesText : Side → String
  | .cfg => excerpt source 84 84
  | .bir => excerpt source 145 145

theorem reference_source : reference.reader referenceText = some reference.erase := by
  decide +kernel

theorem alias_source : referenceAlias.reader (excerpt source 56 56) = some referenceAlias.erase := by
  decide +kernel

theorem scan_source (s : Side) : (scan s).reader (scanText s) = some (scan s).erase := by
  cases s <;> decide +kernel

theorem places_source (s : Side) : (places s).reader (placesText s) = some (places s).erase := by
  cases s <;> decide +kernel

/-- The reference and both optimized scans are linked to the same
equality and structural decision. No primitive is assumed total. -/
def checkedScans : Imports :=
  { checkedLeaves with
    compare := fun x y => reference.checked referenceText (meaning checkedLeaves) (x, y, ())
    alias := fun s x y =>
      (scan s).checked (scanText s) (meaning checkedLeaves) (x, y, ()) }

theorem checked_scans : checkedScans = scans := by
  unfold checkedScans
  rw [checked_leaves]
  simp only [Prove.Source.Typed.Function.checked_eq reference_source,
    Prove.Source.Typed.Function.checked_eq (scan_source _)]
  rfl

/-- Run the final wrappers using only imports linked to checked declarations. -/
def mayAlias (a b : List Key) :=
  referenceAlias.checked (excerpt source 56 56) (meaning checkedScans) (a, b, ())

/-- The same check on a place, including the appropriate root type. -/
def related (s : Side) (a b : Location s) :=
  (places s).checked (placesText s) (meaning checkedScans) (a, b, ())

theorem checked_reference (a b : List Key) :
    checkedScans.compare a b = some (compareSteps a b) := by
  rw [checked_scans]
  exact reference_correct a b

theorem checked_scan (s : Side) (a b : List (Chain.raw s).Step) :
    checkedScans.alias s a b =
      some (aliases (a.map (project s)) (b.map (project s))) := by
  rw [checked_scans]
  exact scan_correct s a b

theorem checked_alias (a b : List Key) : mayAlias a b = some (aliases a b) := by
  rw [mayAlias, checked_scans, Prove.Source.Typed.Function.checked_eq alias_source]
  exact reference_alias a b

theorem checked_places (s : Side) (a b : Location s) :
    related s a b = some (sameRoot s a.root b.root &&
      aliases (a.steps.map (project s)) (b.steps.map (project s))) := by
  rw [related, checked_scans, Prove.Source.Typed.Function.checked_eq (places_source s)]
  exact places_correct s a b

theorem mayAlias_false (a b : List Key) : mayAlias a b = some false ↔ Apart a b := by
  rw [checked_alias, Option.some.injEq, aliases_false]

theorem three_agree {rename : Temp → UInt32} {xs ys : List CfgStep} {ps qs : List Bir}
    (left : Lowered rename xs ps) (right : Lowered rename ys qs) :
    checkedScans.alias .cfg xs ys = mayAlias (xs.map Step.eraseIndex) (ys.map Step.eraseIndex) ∧
    checkedScans.alias .bir ps qs = checkedScans.alias .cfg xs ys := by
  rw [checked_scan, checked_scan, checked_alias]
  exact ⟨rfl, congrArg some (chain_alias left right)⟩

end Blood.Compiler.Overlap.Tests
