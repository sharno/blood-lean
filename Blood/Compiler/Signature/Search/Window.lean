import Blood.Compiler.Signature.Canonical

namespace Blood.Compiler.Signature.Search
open Overlap (Key)

/-- Every candidate insertion point lies in [lo, hi]. Outside those
bounds the comparison with p has already been established. -/
structure Window (ps : List ParamPath) (p : ParamPath) (lo hi : Nat) : Prop where
  /-- Subtraction in the midpoint expression is safe. -/
  order : lo ≤ hi
  /-- The upper bound may point one past the last element. -/
  within : hi ≤ ps.length
  /-- All positions already excluded on the left. -/
  left : ∀ {i a}, ps[i]? = some a → i < lo → Before a p
  /-- All positions already excluded on the right. -/
  right : ∀ {i a}, ps[i]? = some a → hi ≤ i → Le p a

/-- At the first non-smaller element, the two bounds coincide. -/
abbrev Cut (ps : List ParamPath) (p : ParamPath) (pos : Nat) := Window ps p pos pos

variable {ps : List ParamPath} {p a b : ParamPath} {i j lo hi pos : Nat}

theorem ordered_at (ordered : ps.Pairwise Le)
    (first : ps[i]? = some a) (last : ps[j]? = some b) (le : i ≤ j) : Le a b := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨r, rfl⟩ := List.getElem?_eq_some_iff.mp last
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact .refl _
  · exact List.pairwise_iff_getElem.mp ordered i j l r lt

theorem full (ps : List ParamPath) (p : ParamPath) : Window ps p 0 ps.length := by
  refine ⟨Nat.zero_le _, Nat.le_refl _, fun _ lt => False.elim (Nat.not_lt_zero _ lt), ?_⟩
  intro i a hit ge
  exact False.elim (Nat.not_lt_of_le ge (List.getElem?_eq_some_iff.mp hit).choose)

theorem Window.raise (w : Window ps p lo hi) (ordered : ps.Pairwise Le)
    (hit : ps[i]? = some a) (inside : i < hi) (lt : Before a p) :
    Window ps p (i + 1) hi := by
  refine ⟨inside, w.within, ?_, w.right⟩
  exact fun h j => (ordered_at ordered h hit (Nat.le_of_lt_succ j)).trans_before lt

theorem Window.lower (w : Window ps p lo hi) (ordered : ps.Pairwise Le)
    (hit : ps[i]? = some a) (inside : lo ≤ i) (ge : Le p a) : Window ps p lo i :=
  ⟨inside, Nat.le_of_lt (List.getElem?_eq_some_iff.mp hit).choose, w.left,
    fun h j => ge.trans (ordered_at ordered hit h j)⟩

theorem Cut.lt (c : Cut ps p pos) (hit : ps[i]? = some a) : i < pos ↔ Before a p := by
  refine ⟨c.left hit, ?_⟩
  intro before
  exact Nat.lt_of_not_ge (fun ge => before.not_le (c.right hit ge))

theorem Cut.unique (first : Cut ps p i) (second : Cut ps p j) : i = j := by
  have atMost {i j : Nat} (l : Cut ps p i) (r : Cut ps p j) : i ≤ j := by
    apply Nat.le_of_not_gt
    intro lt
    have hit := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le lt l.within)
    exact (l.left hit lt).not_le (r.right hit (Nat.le_refl _))
  exact Nat.le_antisymm (atMost first second) (atMost second first)

theorem Cut.member (c : Cut ps p pos) (ordered : ps.Pairwise Le) :
    ps[pos]? = some p ↔ p ∈ ps := by
  refine ⟨List.mem_of_getElem?, ?_⟩
  intro mem
  obtain ⟨j, hit⟩ := List.mem_iff_getElem?.mp mem
  have le := Nat.le_of_not_gt (fun lt => Before.irrefl p (c.left hit lt))
  have bound := Nat.lt_of_le_of_lt le (List.getElem?_eq_some_iff.mp hit).choose
  have atPos := List.getElem?_eq_getElem bound
  exact atPos.trans (congrArg some ((ordered_at ordered atPos hit le).antisymm
    (c.right atPos (Nat.le_refl _))))

end Blood.Compiler.Signature.Search
