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
def cuts : List Nat := [104, 80, 65, 73, 101, 58, 58, 66, 105]

private theorem fromLine1 :
    locateLines ((numbered kernel).take 104) =
      some (ordered.filter fun x => x.first ≤ 104) := by
  decide +kernel

private theorem fromLine105 :
    locateLines (((numbered kernel).drop 104).take 80) =
      some (ordered.filter fun x => x.first > 104 ∧ x.first ≤ 184) := by
  decide +kernel

private theorem fromLine185 :
    locateLines (((numbered kernel).drop 184).take 65) =
      some (ordered.filter fun x => x.first > 184 ∧ x.first ≤ 249) := by
  decide +kernel

private theorem fromLine250 :
    locateLines (((numbered kernel).drop 249).take 73) =
      some (ordered.filter fun x => x.first > 249 ∧ x.first ≤ 322) := by
  decide +kernel

private theorem fromLine323 :
    locateLines (((numbered kernel).drop 322).take 101) =
      some (ordered.filter fun x => x.first > 322 ∧ x.first ≤ 423) := by
  decide +kernel

private theorem fromLine424 :
    locateLines (((numbered kernel).drop 423).take 58) =
      some (ordered.filter fun x => x.first > 423 ∧ x.first ≤ 481) := by
  decide +kernel

private theorem fromLine482 :
    locateLines (((numbered kernel).drop 481).take 58) =
      some (ordered.filter fun x => x.first > 481 ∧ x.first ≤ 539) := by
  decide +kernel

private theorem fromLine540 :
    locateLines (((numbered kernel).drop 539).take 66) =
      some (ordered.filter fun x => x.first > 539 ∧ x.first ≤ 605) := by
  decide +kernel

private theorem fromLine606 :
    locateLines (((numbered kernel).drop 605).take 105) =
      some (ordered.filter fun x => x.first > 605 ∧ x.first ≤ 710) := by
  decide +kernel

private theorem fromLine711 :
    locateLines ((numbered kernel).drop 710) =
      some (ordered.filter fun x => x.first > 710) := by
  decide +kernel

/-- Every line of the file has been scanned. The expected list is
checked against the discovered names and both boundaries of each body. -/
theorem all_located : locations kernel cuts = some ordered := by
  simp only [locations, cuts, sections, List.drop_drop, Nat.reduceAdd, List.mapM_cons,
    List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    fromLine1, fromLine105, fromLine185, fromLine250, fromLine323,
    fromLine424, fromLine482, fromLine540, fromLine606, fromLine711]
  decide +kernel

theorem exact_sites : ordered.Perm (graphs ++ numeric) := by decide +kernel

theorem size : ordered.length = 50 ∧ (ordered.map Site.name).Nodup := by decide +kernel

end Blood.Surface.Tests.Inventory
