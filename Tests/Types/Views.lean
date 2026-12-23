import Tests.Types.Walk
import Blood.Compiler.Types.Nested

namespace Blood.Compiler.Types.Tests
open Views

set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

private def nested : Arena Unit :=
  ⟨[.text, .view 0, .view 1, .mut 0, .mut 1, .slice 0, .slice 1, .array 4 0, .array 4 1,
    .buf 0, .buf 1, .tuple [0, 1], .tuple [0, 0], .named [0] false [0], .named [0] false [1],
    .fn [(.view, 0)] 0, .fn [(.view, 1)] 0, .fn [(.view, 0)] 1,
    .closure [(.move, 0)] 0 true, .closure [(.move, 0)] 1 true,
    .view 5, .view 6], fun _ => ()⟩

theorem invariance :
    [(3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (13, 14), (15, 16), (15, 17),
     (18, 19), (20, 21)].all (fun (i, j) => [Rule.collapse, .distinct, .exact].all fun r =>
       decide (compareRoots nested i j r = some .differ ∧
         compareRoots nested j i r = some .differ)) = true := by decide +kernel

example : compareRoots nested 0 2 .collapse = some .same := by decide +kernel
example : compareRoots nested 0 2 .distinct = some .differ := by decide +kernel
example : compareRoots nested 0 2 .exact = some .differ := by decide +kernel
example : compareRoots nested 5 20 .collapse = some .same := by decide +kernel

-- The two branches of the finite walk cross the inline threshold at
-- different offsets. A malformed chain is distinct from a view-only cycle.
private def long : Arena Unit :=
  ⟨[.bool] ++ (List.range 21).map Ty.view ++ [.view 99] ++
    (List.range 19).map (fun i => .view (i + 22)) ++ [.view 42, .view 44, .view 43] ++
    (List.range 19).map (fun i => .view (i + 44)), fun _ => ()⟩

theorem peel_cases :
    peel long.nodes 20 = some (.base 0) ∧ peel long.nodes 21 = some (.base 0) ∧
    peel long.nodes 38 = some (.malformed 99) ∧ peel long.nodes 39 = some (.malformed 99) ∧
    peel long.nodes 42 = some .cycle ∧ peel long.nodes 43 = some .cycle ∧
    peel long.nodes 63 = some .cycle := by decide +kernel

theorem compare_cases :
    compareRoots long 20 21 .collapse = some .same ∧
    compareRoots long 20 21 .distinct = some .differ ∧
    compareRoots long 42 63 .collapse = some .same ∧
    compareRoots long 42 63 .exact = some .same ∧
    compareRoots long 63 20 .collapse = some .differ ∧
    compareRoots long 63 39 .collapse = some .malformed ∧
    compareRoots long 39 63 .collapse = some .malformed ∧
    compareRoots long 99 99 .exact = some .same ∧
    compareRoots long 1 99 .exact = some .malformed := by decide +kernel

theorem exported_relations {δ : Type} [DecidableEq δ] {b : Body} (member : b ∈ Signature.Tests.graphs)
    (resolve : Path → δ) {x y : Nat} (hx : x < b.types.length) (hy : y < b.types.length) (r : Rule) :
    let a := (⟨b.types, resolve⟩ : Arena δ)
    Decides (compareRoots a x y r) (Related a x y r) := by
  exact compare_correct (a := ⟨b.types, resolve⟩) (table_closed member)
    (table_small member) hx hy r

end Blood.Compiler.Types.Tests
