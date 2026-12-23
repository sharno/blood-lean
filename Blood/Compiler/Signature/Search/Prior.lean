import Blood.Compiler.Signature.Search.Common

namespace Blood.Compiler.Signature.Search
open Overlap (Key)

variable {ps : List ParamPath} {p q prev : ParamPath} {pos hi k : Nat} {m : Mode}

/-- A candidate for a missing key must lie strictly before the cut. -/
theorem Cut.prior (cut : Cut ps p pos) (absent : p ∉ ps)
    (member : q ∈ ps) (hit : Subsumes m q p) :
    ∃ i, ps[i]? = some q ∧ i < pos := by
  obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp member
  refine ⟨i, read, (cut.lt read).mpr ?_⟩
  rcases hit.le.or_eq with lt | eq
  · exact lt
  · exact False.elim (absent (eq ▸ member))

theorem Cut.first (cut : Cut ps p 0) (absent : p ∉ ps) : ¬ Includes m ps p := by
  rintro ⟨_, mem, covers⟩
  obtain ⟨i, _, before⟩ := cut.prior absent mem covers
  exact Nat.not_lt_zero i before

/-- The predecessor can be read whenever the cut is positive. -/
theorem Cut.read (cut : Cut ps p pos) (positive : 0 < pos) :
    ∃ prev, ps[pos - 1]? = some prev ∧ Before prev p := by
  have bound : pos - 1 < pos := by omega
  have read := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le bound cut.within)
  exact ⟨_, read, cut.left read bound⟩

/-- Every possible representative is a common ancestor of the query
and the predecessor. The predecessor itself need not represent the query. -/
theorem Cut.ancestor (cut : Cut ps p pos) (ord : ps.Pairwise Le) (absent : p ∉ ps)
    (read : ps[pos - 1]? = some prev) (positive : 0 < pos) (mem : q ∈ ps)
    (sub : Subsumes m q p) : Covers q prev := by
  obtain ⟨i, hit, before⟩ := cut.prior absent mem sub
  exact sub.toCovers.between (ordered_at ord hit read (by omega)) (cut.left read (by omega)).le

/-- In ordinary mode, a missing query is subsumed exactly when its
immediate predecessor is a prefix. -/
theorem Cut.plain_iff (cut : Cut ps p pos) (can : Canonical .plain ps)
    (absent : p ∉ ps) (read : ps[pos - 1]? = some prev) (positive : 0 < pos) :
    Includes .plain ps p ↔ Covers prev p := by
  have mem := List.mem_of_getElem? read
  constructor
  · rintro ⟨q, member, sub⟩
    have pre := cut.ancestor can.sorted absent read positive member sub
    have eq := can.separate member mem (plain.mpr pre)
    exact eq ▸ sub.toCovers
  · exact fun h => ⟨_, mem, plain.mpr h⟩

/-- All loop iterations use a missing prefix of the original key,
shortened only down to its last handle. -/
structure Cursor (ps : List ParamPath) (p : ParamPath) (k hi : Nat) : Prop where
  /-- No handle has been crossed in shortening p. -/
  low : floor p.steps ≤ k
  /-- Prefix reads use at most the original number of steps. -/
  high : k ≤ p.steps.length
  /-- The upper bound is the exact cut for the shortened key. -/
  cut : Cut ps (key p k) hi
  /-- Equality is handled before reaching this iteration. -/
  missing : key p k ∉ ps

/-- Relationship with the immediate predecessor after ruling out hi = 0. -/
structure Prior (ps : List ParamPath) (p : ParamPath) (k hi : Nat) (prev : ParamPath) : Prop
    extends Cursor ps p k hi where
  /-- The predecessor is in range. -/
  positive : 0 < hi
  /-- The exact row read. -/
  read : ps[hi - 1]? = some prev

section
variable (w : Prior ps p k hi prev)
include w

theorem Prior.member : prev ∈ ps := List.mem_of_getElem? w.read

theorem Prior.lt : Before prev (key p k) :=
  w.cut.left w.read (by have := w.positive; omega)

theorem Prior.agree (can : Canonical .through ps) (mem : q ∈ ps)
    (sub : Subsumes .through q (key p k)) :
    prev.input = p.input ∧ floor p.steps ≤ shared prev p k ∧
      Subsumes .through q (key p (shared prev p k)) := by
  have pre := w.cut.ancestor can.sorted w.missing w.read w.positive mem sub
  have len : q.steps.length ≤ shared prev p k :=
    (common prev.steps (key p k).steps).longest pre.prefixOf sub.prefixOf
  have long : floor (key p k).steps ≤ q.steps.length := sub.long
  rw [key_cutoff w.low w.high] at long
  have low := Nat.le_trans long len
  have high := Nat.le_trans (shared_le prev w.high) w.high
  have cover : Covers q (key p (shared prev p k)) :=
    ⟨sub.same, List.prefix_take_iff.mpr
      ⟨sub.prefixOf.trans (key_covers p k).prefixOf, len⟩⟩
  exact ⟨pre.same.symm.trans sub.same, low, cover, by
    change floor (key p _).steps ≤ _
    rw [key_cutoff low high]
    exact long⟩

/-- The shorter key captures every remaining candidate, even if a
non-ancestor sits between a candidate and the old search position. -/
theorem Prior.reduce (can : Canonical .through ps) (low : floor p.steps ≤ shared prev p k) :
    Includes .through ps (key p k) ↔ Includes .through ps (key p (shared prev p k)) := by
  have le := shared_le prev w.high
  constructor
  · rintro ⟨q, mem, sub⟩
    exact ⟨q, mem, (w.agree can mem sub).2.2⟩
  · rintro ⟨q, mem, sub⟩
    have hit := key_sub low (Nat.le_trans le w.high)
    have pre := key_chain p le
    exact ⟨q, mem, sub.trans (hit.between pre.le (key_covers p k)).1⟩

/-- Re-searching only before the predecessor is sufficient. -/
theorem Prior.restrict (ord : ps.Pairwise Le) (same : prev.input = p.input) :
    Window ps (key p (shared prev p k)) 0 (hi - 1) :=
  ⟨Nat.zero_le _, Nat.le_trans (Nat.sub_le _ _) w.cut.within,
    fun _ lt => False.elim (Nat.not_lt_zero _ lt),
    fun h j => (precedes same w.high).le.trans (ordered_at ord w.read h j)⟩

/-- A diverging predecessor with no later handle would itself have
been subsumed by any earlier representative, contradicting canonicality. -/
theorem Prior.must_cross (can : Canonical .through ps) (hit : Includes .through ps (key p k))
    (diff : prev.steps.length ≠ shared prev p k) :
    shared prev p k < floor prev.steps := by
  obtain ⟨q, mem, sub⟩ := hit
  obtain ⟨same, _, sufficient⟩ := w.agree can mem sub
  have len := Nat.le_trans (shared_le prev w.high) w.high
  apply Nat.lt_of_not_ge
  intro h
  have throughPrev : Subsumes .through (key p (shared prev p k)) prev :=
    ⟨precedes same w.high, by rw [key_size len]; exact h⟩
  have eq := can.separate mem w.member (sufficient.trans throughPrev)
  have short := sufficient.prefixOf.length_le
  rw [key_size len, eq] at short
  exact diff (Nat.le_antisymm short (common _ _).left)

end

theorem at_cutoff (ps : List ParamPath) (p : ParamPath) :
    Includes .through ps (key p (floor p.steps)) ↔ key p (floor p.steps) ∈ ps := by
  have h := floor_length p.steps
  refine ⟨?_, fun mem => ⟨_, mem, .refl _ _⟩⟩
  rintro ⟨q, mem, sub⟩
  have long : floor (key p (floor p.steps)).steps ≤ q.steps.length := sub.long
  rw [key_cutoff (Nat.le_refl _) h] at long
  have eq := sub.prefixOf.eq_of_length_le (by rw [key_size h]; exact long)
  exact sub.toCovers.antisymm ⟨sub.same.symm, by rw [eq]; exact List.prefix_refl _⟩ ▸ mem

end Blood.Compiler.Signature.Search
