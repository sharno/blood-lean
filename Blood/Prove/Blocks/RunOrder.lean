import Blood.Prove.Blocks.Order

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

namespace Order

theorem two_eq (a b : Nat) (rank : List UInt32) :
    two.eval (a :: b :: [], rank, ()) =
      (do
        let x ← rank[a]?
        let y ← rank[b]?
        if x ≤ y then some [a,b] else some [b,a]) := by
  change (((rank[a]?).bind fun x => (rank[b]?).bind fun y => some (decide (x ≤ y))).bind
    fun ok => if ok then some [a,b] else some [b,a]) = _
  cases rank[a]? <;> cases rank[b]? <;> first | rfl | simp

/-- The short branches and the general branch all return the original
parameter values. In particular the in-place sort targets only the local. -/
theorem run_eq (ops : Ops) (budget : Nat) (xs : List Nat) (rank : List UInt32) :
    program.run ops budget (xs, rank, ()) =
      (arrange ops xs rank).map fun ys => (ys, xs, rank, ()) := by
  cases xs with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      cases tail with
      | nil =>
        change ((two.eval (a :: b :: [], rank, ())).bind fun ys => some (ys, [a,b], rank, ())) = _
        rw [two_eq]
        simp only [arrange, List.length_cons, List.length_nil, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.bind_eq_bind, Option.bind_some, Nat.reduceLeDiff,
          ↓reduceIte]
        cases rank[a]? <;> cases rank[b]? <;> first | rfl | (simp; split <;> rfl)
      | cons c rest =>
        change many.run ops budget (a :: b :: c :: rest, rank, ()) = _
        rw [many_eq]
        have ne : (a :: b :: c :: rest).length ≠ 2 := by simp
        have big : ¬(a :: b :: c :: rest).length ≤ 1 := by simp
        rw [arrange, ite_eq_right big, ite_eq_right ne]
        cases (a :: b :: c :: rest).mapM (decorate rank) <;> rfl

/-- The rank table covers each identifier that occurs in the vector. -/
def Covered (rank : List UInt32) (xs : List Nat) : Prop :=
  ∀ x ∈ xs, x < rank.length

theorem decorate_ok {rank : List UInt32} {xs : List Nat} (covered : Covered rank xs) :
    ∃ rows, xs.mapM (decorate rank) = some rows ∧ rows.map Ranked.block = xs ∧
      ∀ row ∈ rows, rank[row.block]? = some row.rank := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons a rest ih =>
    have ha := covered a (by simp)
    obtain ⟨rows, success, back, agree⟩ := ih fun i h => covered i (List.mem_cons_of_mem a h)
    have key : decorate rank a = some ⟨rank[a], a⟩ := by
      simp [decorate, List.getElem?_eq_getElem ha]
    refine ⟨⟨rank[a], a⟩ :: rows, by simp [key, success], by simp [back], ?_⟩
    intro row member
    rcases List.mem_cons.mp member with h | h
    · subst row; exact List.getElem?_eq_getElem ha
    · exact agree row h

end Order

end Blood.Prove.Blocks
