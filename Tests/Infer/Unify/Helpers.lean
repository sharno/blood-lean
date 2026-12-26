import Blood.Compiler.Infer.Unify.Strip.Execute
import Blood.Compiler.Infer.Unify.Allowance
import Tests.Infer.Unify.Vectors

namespace Blood.Compiler.Infer.Tests
open Unify
open Prove.Source.Typed.Control (Routine)
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

/-- Lines 387–401 of compiler/check/types/infer.blood. -/
def stripText := include_str "../../../bridge/upstream/infer_strip_view.blood"

/-- Lines 431–435. The inline attribute is outside the function. -/
def allowanceText := include_str "../../../bridge/upstream/infer_memoize_pair.blood"

theorem strip_source : Surface.parse stripText = some Strip.code.erase := by decide +kernel

theorem allowance_source : Surface.parse allowanceText = some Allowance.code.erase := by
  decide +kernel

/-- The guard gets one final visit after the last possible view hop. -/
def stripView (ns : List Ty) (t : TypeId) (rel : Types.Rel) : Option TypeId :=
  Strip.code.checked stripText Strip.machine (ns.length+1) (ns, t, rel, ())

theorem stripView_eq (ns : List Ty) (t : TypeId) (rel : Types.Rel) :
    stripView ns t rel = some (strip ns t rel) := by
  rw [stripView, Routine.checked_eq strip_source, Strip.run]

/-- The pure call inside each parsed binding argument has exactly the
result of the checked public helper, even on malformed inputs. -/
theorem strip_import (ns : List Ty) (t : TypeId) (rel : Types.Rel) :
    Source.make .strip (ns, t, rel, ()) = stripView ns t rel := (stripView_eq ..).symm

/-- Keep both the decision and the new value of the mutable parameter. -/
def memoizePair (m : Memo) : Option (Bool × Memo) :=
  (Allowance.code.checkedMut allowanceText Allowance.runtime 0 (m, ())).map fun (b, next, _) =>
    (b, next)

theorem memoizePair_eq (m : Memo) : memoizePair m = some m.spend := by
  rw [memoizePair, Routine.checkedMut_eq allowance_source, Allowance.exact]
  rfl

/-- The comparison's short circuit chooses whether this import runs. -/
theorem allowance_import (go : Go) : (Step.imports go).spend = memoizePair := by
  funext m
  exact (memoizePair_eq m).symm

/-- Cyclic views, missing elements and non-read comparisons. -/
example : stripView [.view 1, .view 0, .unit] ⟨0⟩ .read = some ⟨1⟩ ∧
    stripView [.view 97] ⟨0⟩ .read = some ⟨97⟩ ∧
    stripView [.view 97] ⟨0⟩ .write = some ⟨0⟩ := by
  simp only [stripView_eq]
  decide +kernel

example (solved : List Pair) : memoizePair ⟨1, solved⟩ = some (false, ⟨0, solved⟩) ∧
    memoizePair ⟨0, solved⟩ = some (true, ⟨0, solved⟩) := by
  simp only [memoizePair_eq]
  exact ⟨rfl, rfl⟩

end Blood.Compiler.Infer.Tests
