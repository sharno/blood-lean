import Blood.Compiler.Infer.Fresh.Source.Site
import Blood.Compiler.Infer.Fresh.Source.Code

namespace Blood.Compiler.Infer.Tests.Allocation
open Fresh.Source
open Occurs (State)
open Prove.Source.Typed (Function)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

/-- Pinned source for the origin projection. -/
def location := include_str "../../../bridge/upstream/infer_origin_site.blood"

/-- Pinned allocator, including its error declaration. -/
def fresh := include_str "../../../bridge/upstream/infer_fresh.blood"

/-- The two direct immutable column lookups. -/
def nameLookup := include_str "../../../bridge/upstream/infer_ty_of.blood"

/-- Expectation provenance lookup. -/
def sourceLookup := include_str "../../../bridge/upstream/infer_origin_of.blood"

theorem site_source : Fresh.Site.code.reader location = some Fresh.Site.code.erase := by decide +kernel

theorem fresh_source :
    Surface.parse fresh = some (code.declare .pub "InferTable.fresh" passing) := by decide +kernel

theorem name_source : tyOf.reader nameLookup = some tyOf.erase := by decide +kernel

theorem origin_source : originOf.reader sourceLookup = some originOf.erase := by decide +kernel

/-- Keep the tag in the source interpretation until the method returns. -/
def site (t : Fresh.Site.Tag) (o : Origin) : Option Nat :=
  Fresh.Site.code.checked location Fresh.Site.meaning ((t, o), ())

theorem site_eq (t : Fresh.Site.Tag) (o : Origin) : site t o = some o.site :=
  Function.checked_iff.mpr ⟨site_source, Fresh.Site.exact_site t o⟩

end Blood.Compiler.Infer.Tests.Allocation
