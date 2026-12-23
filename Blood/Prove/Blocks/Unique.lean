import Blood.Prove.Blocks.Contract

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

namespace Order

/-- Two sorted permutations with identical per-rank subsequences agree
element for element. This also holds when identifiers are repeated. -/
theorem unique {xs ys : List Nat} {table : List UInt32}
    (perm : xs.Perm ys) (left : xs.Pairwise (InOrder table)) (right : ys.Pairwise (InOrder table))
    (ties : ∀ x ∈ xs, xs.filter (fun i => table[i]? == table[x]?) =
      ys.filter (fun i => table[i]? == table[x]?)) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact perm.nil_eq
  | cons x xs ih =>
    cases ys with
    | nil => exact perm.eq_nil
    | cons y ys =>
      obtain ⟨l, ol⟩ := List.pairwise_cons.mp left
      obtain ⟨r, oright⟩ := List.pairwise_cons.mp right
      have eq : x = y := by
        have hy := perm.symm.subset (List.mem_cons_self (a := y) (l := ys))
        rcases List.mem_cons.mp hy with same | inside
        · exact same.symm
        have hx := perm.subset (List.mem_cons_self (a := x) (l := xs))
        rcases List.mem_cons.mp hx with same | inside'
        · exact same
        obtain ⟨a, b, ha, hb, le⟩ := l y inside
        have ge := (inOrder_iff hb ha).mp (r x inside')
        have t := ties x (by simp)
        rw [List.filter_cons, List.filter_cons, ha, hb, UInt32.le_antisymm le ge] at t
        simp at t
        exact t.1
      subst y
      apply congrArg (x :: ·)
      apply ih perm.cons_inv ol oright
      intro i member
      have eq := ties i (List.mem_cons_of_mem x member)
      rw [List.filter_cons, List.filter_cons] at eq
      split at eq
      · exact (List.cons.inj eq).2
      · exact eq

/-- Verify a concrete proposed output without unfolding the library
sorting algorithm. The same certificate works for any implementation. -/
theorem result_eq (ops : Ops) (library : LibrarySort ops.sort) {xs ys : List Nat}
    {table : List UInt32} (ok : Covered table xs) (perm : ys.Perm xs)
    (order : ys.Pairwise (InOrder table)) (ties : ∀ x ∈ ys,
      ys.filter (fun i => table[i]? == table[x]?) = xs.filter (fun i => table[i]? == table[x]?)) :
    arrange ops xs table = some ys := by
  obtain ⟨zs, result, sorted⟩ := stable ops ((library_iff _).mp library) ok
  have eq : ys = zs := by
    apply unique (perm.trans sorted.perm.symm) order sorted.sorted
    intro x member
    have covered := ok x (perm.subset member)
    rw [ties x member, List.getElem?_eq_getElem covered, equal_ranks sorted]
  exact eq.symm ▸ result

/-- This includes the case of an arbitrary pair of conforming library
implementations, even if neither of them uses merge sort. -/
theorem independent {ops other : Ops} (std : LibrarySort ops.sort) (std' : LibrarySort other.sort)
    {xs : List Nat} {table : List UInt32} (ok : Covered table xs) :
    arrange ops xs table = arrange other xs table := by
  obtain ⟨zs, result, sorted⟩ := stable other ((library_iff _).mp std') ok
  rw [result]
  apply result_eq ops std ok sorted.perm sorted.sorted
  intro i member
  rw [List.getElem?_eq_getElem (ok i (sorted.perm.subset member)), equal_ranks sorted]

end Order

end Blood.Prove.Blocks
