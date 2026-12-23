import Blood.Prove.Blocks.RunOrder

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

namespace Order

/-- A sorted permutation preserving every already ordered subsequence.
In particular, all occurrences of equal keys stay in their input order. -/
structure Stable {α : Type} (le : α → α → Prop) (xs ys : List α) : Prop where
  /-- No missing, new or duplicated elements. -/
  perm : ys.Perm xs
  /-- All earlier elements have at most the key of later elements. -/
  sorted : ys.Pairwise le
  /-- The ordered parts of the input are kept in relative order. -/
  keeps : ∀ zs : List α, zs.Sublist xs → zs.Pairwise le → zs.Sublist ys

theorem Stable.unchanged {α : Type} {le : α → α → Prop} {xs : List α}
    (ok : xs.Pairwise le) : Stable le xs xs :=
  ⟨.refl _, ok, fun _ sub _ => sub⟩

theorem Stable.swap {α : Type} {le : α → α → Prop} {x y : α} (out : ¬ le x y)
    (ok : le y x) : Stable le [x, y] [y, x] := by
  refine ⟨.swap x y [], List.pairwise_pair.mpr ok, ?_⟩
  intro zs sub sorted
  rcases List.sublist_cons_iff.mp sub with right | ⟨rest, rfl, restSub⟩
  · exact right.trans (List.singleton_sublist.mpr (by simp))
  rcases List.sublist_cons_iff.mp restSub with nil | ⟨last, rfl, nil⟩
  · rw [List.sublist_nil.mp nil]
    exact List.singleton_sublist.mpr (by simp)
  · rw [List.sublist_nil.mp nil] at sorted
    exact False.elim (out (List.pairwise_pair.mp sorted))

/-- Projection of a stable permutation when the associated keys
determine the same order before and after mapping. -/
theorem Stable.project {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {xs ys : List α} (sort : Stable r xs ys) (f : α → β)
    (eq : ∀ a ∈ xs, ∀ b ∈ xs, r a b ↔ s (f a) (f b)) :
    Stable s (xs.map f) (ys.map f) := by
  refine ⟨sort.perm.map f, List.pairwise_map.mpr ?_, ?_⟩
  · exact sort.sorted.imp_of_mem fun h k =>
      (eq _ (sort.perm.mem_iff.mp h) _ (sort.perm.mem_iff.mp k)).mp
  · intro zs sub ordered
    obtain ⟨rows, inside, rfl⟩ := List.sublist_map_iff.mp sub
    rw [List.pairwise_map] at ordered
    exact (sort.keeps rows inside (ordered.imp_of_mem fun h k =>
      (eq _ (inside.subset h) _ (inside.subset k)).mpr)).map f

/-- Standard sort contract for the source comparison on RankedBlock. -/
def CorrectSort (sort : List Ranked → List Ranked) : Prop :=
  ∀ rows, Stable (fun a b => a.rank ≤ b.rank) rows (sort rows)

/-- One executable model of the documented Vec.sort behavior. -/
def byRank (rows : List Ranked) := rows.mergeSort (fun a b => decide (a.rank ≤ b.rank))

theorem byRank_correct : CorrectSort byRank := by
  let le := fun a b : Ranked => decide (a.rank ≤ b.rank)
  have trans : ∀ a b c, le a b → le b c → le a c := by
    simp only [le, decide_eq_true_eq]
    exact fun _ _ _ => UInt32.le_trans
  have total : ∀ a b, le a b || le b a := by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => UInt32.le_total ..
  intro xs
  refine ⟨List.mergeSort_perm xs le, ?_, ?_⟩
  · exact (List.pairwise_mergeSort trans total xs).imp fun h => of_decide_eq_true h
  · intro zs sub order
    exact List.sublist_mergeSort trans total (order.imp fun h => decide_eq_true h) sub

/-- Compare original ids through successful lookups. No default rank
is assigned to a block missing from the table. -/
def InOrder (table : List UInt32) (x y : Nat) : Prop :=
  ∃ a b, table[x]? = some a ∧ table[y]? = some b ∧ a ≤ b

theorem inOrder_iff {table : List UInt32} {x y : Nat} {a b : UInt32}
    (ha : table[x]? = some a) (hb : table[y]? = some b) :
    InOrder table x y ↔ a ≤ b := by simp [InOrder, ha, hb]

theorem stable_many (ops : Ops) (correct : CorrectSort ops.sort)
    {xs : List Nat} {rank : List UInt32} (big : 3 ≤ xs.length) (ok : Covered rank xs) :
    ∃ ys, arrange ops xs rank = some ys ∧ Stable (InOrder rank) xs ys := by
  obtain ⟨rows, success, back, valid⟩ := decorate_ok ok
  refine ⟨(ops.sort rows).map Ranked.block, ?_, ?_⟩
  · simp only [arrange, show ¬ xs.length ≤ 1 by omega, show xs.length ≠ 2 by omega,
      ↓reduceIte, success, Option.bind_eq_bind, Option.bind_some]
    rfl
  · rw [← back]
    exact (correct rows).project Ranked.block fun x hx y hy =>
      (inOrder_iff (valid x hx) (valid y hy)).symm

theorem stable_two (ops : Ops) (a b : Nat) {rank : List UInt32} (ok : Covered rank [a,b]) :
    ∃ ys, arrange ops [a,b] rank = some ys ∧ Stable (InOrder rank) [a,b] ys := by
  have ha := List.getElem?_eq_getElem (ok a (by simp))
  have hb := List.getElem?_eq_getElem (ok b (by simp))
  simp only [arrange, List.length_cons, List.length_nil, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.bind_eq_bind, Option.bind_some, Nat.reduceLeDiff,
    ↓reduceIte, ha, hb]
  split
  · exact ⟨_, rfl, .unchanged (List.pairwise_pair.mpr ((inOrder_iff ha hb).mpr ‹_›))⟩
  · rename_i bad
    exact ⟨_, rfl, .swap (mt (inOrder_iff ha hb).mp bad)
      ((inOrder_iff hb ha).mpr ((UInt32.le_total _ _).resolve_left bad))⟩

theorem stable (ops : Ops) (correct : CorrectSort ops.sort)
    {xs : List Nat} {rank : List UInt32} (ok : Covered rank xs) :
    ∃ ys, arrange ops xs rank = some ys ∧ Stable (InOrder rank) xs ys := by
  match xs with
  | [] => exact ⟨[], rfl, .unchanged .nil⟩
  | [x] => exact ⟨[x], rfl, .unchanged (by simp)⟩
  | [x,y] => exact stable_two ops x y ok
  | _ :: _ :: _ :: _ => exact stable_many ops correct (by simp) ok

/-- The source program succeeds and preserves both arguments. The
result is a stable permutation for every valid table and input size. -/
theorem sound (ops : Ops) (correct : CorrectSort ops.sort)
    {xs : List Nat} {rank : List UInt32} (ok : Covered rank xs) (budget : Nat) :
    ∃ ys, program.run ops budget (xs, rank, ()) = some (ys, xs, rank, ()) ∧
      Stable (InOrder rank) xs ys := by
  obtain ⟨ys, result, sorted⟩ := stable ops correct ok
  exact ⟨ys, by rw [run_eq, result]; rfl, sorted⟩

end Order

end Blood.Prove.Blocks
