import Tests.Own.Raw
import Blood.Compiler.Own.Raw.Source.Batch

namespace Blood.Compiler.Own.Tests.Construction
open Surface.Tests Raw Raw.Source

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

theorem new_source : Surface.parse (excerpt source 5 7) = some treeNew.erase := by
  decide +kernel

theorem lookup_source : rootOpt.reader (excerpt source 10 17) = some rootOpt.erase := by
  decide +kernel

theorem root_source : Surface.parse (excerpt source 19 32) = some root.erase := by
  decide +kernel

theorem child_source : Surface.parse (excerpt source 34 53) = some child.erase := by
  decide +kernel

/-- Initialize the concrete columns only after checking the source. -/
def makeTree : Option State :=
  if Surface.parse (excerpt source 5 7) = some treeNew.erase then treeNew.run else none

theorem new_ok : makeTree = some State.empty := by
  rw [makeTree, ite_eq_left new_source, initialized]

/-- The lookup wrapper has no imports. -/
def lookup : Lookup := fun t r =>
  rootOpt.checked (excerpt source 10 17) (meaning unavailable) (t, r, ())

theorem lookup_ok (s : State) (r : Root) : lookup s r = some (s.rootOpt r) := by
  rw [lookup, Prove.Source.Typed.Function.checked_eq lookup_source]
  exact lookup_exact _ _

/-- Root calls link to the checked lookup. -/
def addRoot (s : State) (r : Root) : Option Answer :=
  root.checked (excerpt source 19 32) lookup s (r, ())

theorem root_ok (s : State) {r : Root} (fits : Sized r) :
    addRoot s r = some (s.root r) := by
  rw [addRoot, Raw.Source.Function.checked, ite_eq_left root_source]
  exact root_exact lookup_ok _ fits

/-- Child calls are leaves in this group. -/
def addChild (s : State) (i : Id) (x : Overlap.Key) : Option Answer :=
  child.checked (excerpt source 34 53) unavailable s (i, x, ())

/-- Both mutating imports are checked against their definitions. -/
def library : Imports := ⟨addRoot, addChild⟩

theorem linked : LinkedImports library := by
  refine ⟨fun s _ => root_ok s, ?_⟩
  intro s i x align room order
  change addChild s i x = _
  rw [addChild, Raw.Source.Function.checked, ite_eq_left child_source]
  exact child_exact _ _ _ align room order

theorem intern_source : Surface.parse (excerpt source 55 59) = some intern.erase := by
  decide +kernel

theorem extend_source : Surface.parse (excerpt source 61 65) = some extend.erase := by
  decide +kernel

/-- Source of the initial interning call and every imported function. -/
def insert (s : State) (a : Address) : Option Answer :=
  intern.checked (excerpt source 55 59) library s (a.root, a.steps, ())

theorem insert_ok (s : State) (a : Address) (fits : Sized a.root)
    (ok : Ready s (a.steps.length + 1)) : insert s a = s.intern a := by
  rw [insert, Wrapper.checked, ite_eq_left intern_source]
  exact intern_exact linked fits ok

/-- Source of the separate extension helper. -/
def project (s : State) (i : Id) (xs : List Overlap.Key) : Option Answer :=
  extend.checked (excerpt source 61 65) library s (i, xs, ())

theorem project_ok (s : State) (i : Id) (xs : List Overlap.Key)
    (ok : Ready s xs.length) : project s i xs = s.extend i xs := by
  rw [project, Wrapper.checked, ite_eq_left extend_source]
  exact extend_exact linked i xs ok

/-- The independent lexical pass must find one declaration for each
proved body and no others in the pinned prefix. -/
def bodies : List (Surface.Function × Nat × Nat) :=
  [(treeNew.erase, 5, 7), (rootOpt.erase, 10, 17), (root.erase, 19, 32),
    (child.erase, 34, 53), (intern.erase, 55, 59), (extend.erase, 61, 65),
    (Euler.program.erase, 68, 98), (Own.Source.covers.erase, 102, 107),
    (Own.Source.overlaps.erase, 111, 118)]

theorem locations : Surface.locations source =
    some (bodies.map fun (f, start, stop) => ⟨f.name, start, stop⟩) := by
  decide +kernel

theorem complete :
    bodies.mapM (fun (_, start, stop) => Surface.parse (excerpt source start stop)) =
      some (bodies.map Prod.fst) := by
  decide +kernel

end Blood.Compiler.Own.Tests.Construction
