import Tests.Surface

namespace Blood.Surface.Tests.Inventory

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
-- Check the slices consecutively so their reduction caches do not overlap.
set_option Elab.async false

/-- The two graph routines and both methods. -/
def graphs : List Site := [⟨"dom_between_with", 7, 32⟩, ⟨"cmp", 40, 40⟩,
  ⟨"unordered", 41, 41⟩, ⟨"sort_rpo", 45, 53⟩]

/-- The numeric declarations, grouped by their proof. -/
def numeric := sites ++ payloadSites ++ imperativeSites

private def insert (x : Site) : List Site → List Site
  | [] => [x]
  | y :: ys => if x.first ≤ y.first then x :: y :: ys else y :: insert x ys

/-- Locations in the order in which they should be found in the file. -/
def ordered := (graphs ++ numeric).foldr insert []

/-- Section lengths. The suffix after the last section is scanned too. -/
def cuts : List Nat := [106, 80, 66, 73, 69, 84, 79, 73, 70]

private theorem fromLine1 :
    locateLines ((numbered kernel).take 106) =
      some (ordered.filter fun x => x.first ≤ 106) := by
  decide +kernel

private theorem fromLine107 :
    locateLines (((numbered kernel).drop 106).take 80) =
      some (ordered.filter fun x => x.first > 106 ∧ x.first ≤ 186) := by
  decide +kernel

private theorem fromLine187 :
    locateLines (((numbered kernel).drop 186).take 66) =
      some (ordered.filter fun x => x.first > 186 ∧ x.first ≤ 252) := by
  decide +kernel

private theorem fromLine253 :
    locateLines (((numbered kernel).drop 252).take 73) =
      some (ordered.filter fun x => x.first > 252 ∧ x.first ≤ 325) := by
  decide +kernel

private theorem fromLine326 :
    locateLines (((numbered kernel).drop 325).take 69) =
      some (ordered.filter fun x => x.first > 325 ∧ x.first ≤ 394) := by
  decide +kernel

private theorem fromLine395 :
    locateLines (((numbered kernel).drop 394).take 84) =
      some (ordered.filter fun x => x.first > 394 ∧ x.first ≤ 478) := by
  decide +kernel

private theorem fromLine479 :
    locateLines (((numbered kernel).drop 478).take 79) =
      some (ordered.filter fun x => x.first > 478 ∧ x.first ≤ 557) := by
  decide +kernel

private theorem fromLine558 :
    locateLines (((numbered kernel).drop 557).take 73) =
      some (ordered.filter fun x => x.first > 557 ∧ x.first ≤ 630) := by
  decide +kernel

private theorem fromLine631 :
    locateLines (((numbered kernel).drop 630).take 70) =
      some (ordered.filter fun x => x.first > 630 ∧ x.first ≤ 700) := by
  decide +kernel

private theorem fromLine701 :
    locateLines ((numbered kernel).drop 700) =
      some (ordered.filter fun x => x.first > 700) := by
  decide +kernel

/-- Every line of the file has been scanned. The expected list is
checked against the discovered names and both boundaries of each body. -/
theorem all_located : locations kernel cuts = some ordered := by
  simp only [locations, cuts, sections, List.drop_drop, Nat.reduceAdd, List.mapM_cons,
    List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    fromLine1, fromLine107, fromLine187, fromLine253, fromLine326,
    fromLine395, fromLine479, fromLine558, fromLine631, fromLine701]
  decide +kernel

theorem exact_sites : ordered.Perm (graphs ++ numeric) := by decide +kernel

theorem size : ordered.length = 44 ∧ (ordered.map Site.name).Nodup := by decide +kernel

end Blood.Surface.Tests.Inventory
