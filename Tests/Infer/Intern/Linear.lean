import Blood.Compiler.Infer.Intern.Source.Linear

namespace Blood.Compiler.Infer.Tests.Intern
open Blood.Compiler.Infer.Intern
open Blood.Compiler.Infer.Intern.Source
open Prove.Source.Typed (Function)
open Prove.Source.Typed.Control (Routine)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-- Pinned IR constructor. -/
def initText := include_str "../../../bridge/upstream/ty_ix_new.blood"

/-- Pinned linear range. -/
def findText := include_str "../../../bridge/upstream/ty_ix_find_linear.blood"

theorem init_syntax : newIndex.reader initText = some newIndex.erase := by decide +kernel
theorem find_syntax : find.reader findText = some find.erase := by decide +kernel

/-- Check the constructor before returning any state. -/
def init (lib : Library) : Option Storage := newIndex.checked initText (meaning lib) ()

/-- Use this pure import in the top-level typed interpreter. -/
def findRow (lib : Library) (nodes : List Ty) (row : Ty) : Option (Option TypeId) :=
  find.checked findText (meaning lib) (nodes, row, ())

theorem init_eq (lib : Library) : init lib = some empty :=
  Function.checked_iff.mpr ⟨init_syntax, new_eq lib⟩

theorem findRow_eq (lib : Library) (nodes : List Ty) (row : Ty) :
    findRow lib nodes row = some (linear nodes row) :=
  Function.checked_iff.mpr ⟨find_syntax, find_eq lib nodes row⟩

end Blood.Compiler.Infer.Tests.Intern
