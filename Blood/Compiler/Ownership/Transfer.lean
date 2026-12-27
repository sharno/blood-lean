import Blood.Compiler.Ownership.Loans

namespace Blood.Compiler.Ownership

variable {α : Type} {b : Body} {s t u : Store α} {p q : Place}
  {v w old : Cell α} {f : Place → Bool} {l : Lender} {ids : List Nat}

theorem Written.keeps (write : Written s t p v) : Preserves s t (· == p) := by
  intro q diff w anchor hit
  rw [write, ite_eq_right (beq_eq_false_iff_ne.mp diff), hit, Option.map_some, anchor.fixed]

theorem Written.safe (write : Written s t p v) (safe : Safe b s) (valid : Valid b s v) :
    Safe b t := by
  intro q w hit
  rw [write] at hit
  split at hit
  · cases hit
    exact valid.revoke write.keeps
  · obtain ⟨cell, prior, rfl⟩ := Option.map_eq_some_iff.mp hit
    exact (safe prior).revoke write.keeps

/-- Moving a handle preserves its own referent. A direct reference
to the moved slot in the value itself is impossible, since its
contents would have to be both a lender and a container of loans. -/
theorem Safe.take (safe : Safe b s) (ok : Store.take p s = some (v, t)) :
    Safe b t ∧ Valid b t v := by
  obtain ⟨prior, _, write⟩ := take_lookup ok
  refine ⟨write.safe safe .hole, ?_⟩
  intro lender mem
  have live := safe prior lender mem
  apply live.keep write.keeps
  cases live with
  | external => rfl
  | @direct q w hit anchor =>
    apply beq_eq_false_iff_ne.mpr
    intro eq
    subst q
    cases prior.symm.trans hit
    rw [anchor.clear] at mem
    contradiction

theorem Safe.put (safe : Safe b s) (valid : Valid b s v) (ok : Store.put p v s = some t) :
    Safe b t := (put_lookup ok).safe safe valid

theorem Safe.move (safe : Safe b s) (ok : Store.move p q s = some t) : Safe b t := by
  obtain ⟨⟨cell, rest⟩, took, put⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨openStore, live⟩ := safe.take took
  exact openStore.put live put

theorem scope_keeps (ok : Store.scopeEnd ids s = some t) :
    Preserves s t (ending ids) := by
  intro q live v anchor hit
  rw [scope_lookup ok, hit, Option.map_some]
  simp only [live, Bool.false_eq_true, ↓reduceIte, anchor.fixed]

theorem Safe.scope (safe : Safe b s) (ok : Store.scopeEnd ids s = some t) : Safe b t := by
  intro p v hit
  rw [scope_lookup ok] at hit
  obtain ⟨w, prev, rfl⟩ := Option.map_eq_some_iff.mp hit
  split
  · exact .hole
  · exact (safe prev).revoke (scope_keeps ok)

variable {dst : Place} {site : Site}

/-- A read can create a loan of an owner or copy an existing handle.
A take moves the entire operand and revokes its storage loans. -/
theorem Safe.read (safe : Safe b s) (ok : Store.read site dst s = some t) : Safe b t := by
  rw [Store.read] at ok
  split at ok
  · exact safe.move ok
  · contradiction
  all_goals
    obtain ⟨cell, hit, put⟩ := Option.bind_eq_some_iff.mp ok
    have valid := safe.fetch hit
    cases cell with
    | hole => contradiction
    | bits | loan | «package» => exact safe.put valid put
    | owner id =>
      simp only at put
      split at put <;> try contradiction
      exact safe.put (.loan (.direct (Option.filter_eq_some_iff.mp hit).1 (.owner id))) put

/-- These are actual lenders read from initialized registers, not
claims copied out of a result signature. -/
theorem gathered {parts : List Nat} {sources : List Lender}
    (ok : Store.gather s parts = some sources) :
    ∀ l ∈ sources, ∃ reg ∈ parts, Store.fetch (temp reg) s = some (.loan l) := by
  induction parts generalizing sources with
  | nil =>
    cases ok
    exact fun _ h => False.elim (List.not_mem_nil h)
  | cons i parts ih =>
    rw [Store.gather, List.mapM_cons] at ok
    obtain ⟨l, hit, more⟩ := Option.bind_eq_some_iff.mp ok
    split at hit <;> try contradiction
    rename_i source got
    cases hit
    obtain ⟨tail, rest, result⟩ := Option.bind_eq_some_iff.mp more
    cases result
    intro lender mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨i, List.mem_cons_self .., got⟩
    · obtain ⟨reg, mem, actual⟩ := ih rest _ later
      exact ⟨reg, List.mem_cons_of_mem _ mem, actual⟩

theorem Safe.gather {parts : List Nat} {sources : List Lender} (safe : Safe b s)
    (ok : Store.gather s parts = some sources) : ∀ l ∈ sources, Backed b s l := by
  intro lender member
  obtain ⟨_, _, actual⟩ := gathered ok _ member
  exact (safe.fetch actual).source

end Blood.Compiler.Ownership
