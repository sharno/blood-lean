import Blood.Compiler.Infer.Zonk.Image

namespace Blood.Compiler.Infer.Zonk
open Unify (norm norm_fixed Fits Growth Pair Signatures children)

variable {nodes before after : List Ty} {a b : Arena} {x y z r : TypeId}
  {row other : Ty} {v : Var} {o : Origin} {n i j : Nat}
variable {xs ys : List Nat} {p : Pair}

theorem Blocked.at_head (bad : Blocked nodes a x v)
    (same : norm nodes a z = norm nodes a x) : Blocked nodes a z v := by
  cases bad with
  | root hit free => exact .root (by rw [same]; exact hit) free
  | child hit head order earlier failure =>
    exact .child (by rw [same]; exact hit) head order earlier failure

theorem Blocked.free (bad : Blocked nodes a x v) :
    ∃ o k, a.table.rows.slots[v.index]? = some (.unbound o k) := by
  induction bad with
  | root _ slot => exact ⟨_, _, slot⟩
  | child _ _ _ _ _ ih => exact ih

/-- An unresolved diagnostic cannot be returned for a solvable tree. -/
theorem Blocked.not_solved (bad : Blocked nodes a x v) : ¬ Solved nodes a x := by
  induction bad with
  | root hit _ =>
    rintro ⟨read, head, _⟩
    rw [hit] at read
    cases read
    contradiction
  | child hit _ order _ _ ih =>
    rintro ⟨read, _, all⟩
    rw [hit] at read
    cases read
    exact ih (all _ (by rw [order]; simp))

private theorem ordered {l r : List Nat} (same : xs ++ i :: l = ys ++ j :: r) :
    i = j ∨ i ∈ ys ∨ j ∈ xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .inl (List.cons.inj same).1
    | cons k ys => exact .inr (.inl (List.mem_cons.mpr (.inl (List.cons.inj same).1)))
  | cons k xs ih =>
    cases ys with
    | nil => exact .inr (.inr (List.mem_cons.mpr (.inl (List.cons.inj same).1.symm)))
    | cons h ys =>
      rcases ih (List.cons.inj same).2 with eq | left | right
      · exact .inl eq
      · exact .inr (.inl (List.mem_cons_of_mem _ left))
      · exact .inr (.inr (List.mem_cons_of_mem _ right))

/-- Even with shared descendants the reported variable is unique.
All siblings preceding the chosen child must be solvable. -/
theorem Blocked.unique {w : Var} (one : Blocked nodes a x v) (two : Blocked nodes a x w) : v = w := by
  induction one with
  | root hit free =>
    cases two with
    | root other _ =>
      rw [hit] at other
      have ext {l r : Var} (eq : l.index = r.index) : l = r := by
        cases l; cases r; simp_all
      exact ext (Ty.infer.inj (Option.some.inj other))
    | child other head =>
      rw [hit] at other
      cases other
      contradiction
  | child hit head order before failure ih =>
    cases two with
    | root other =>
      rw [other] at hit
      cases hit
      contradiction
    | child other _ order' before' failure' =>
      rw [hit] at other
      cases other
      rcases ordered (order.symm.trans order') with eq | left | right
      · subst eq
        exact ih failure'
      · exact False.elim (failure.not_solved (before' _ left))
      · exact False.elim (failure'.not_solved (before _ right))

end Blood.Compiler.Infer.Zonk
