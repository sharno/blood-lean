import Blood.Compiler.Infer.Bind.Correct

namespace Blood.Compiler.Infer

variable {nodes : List Ty} {a b c : Arena} {x v r l : Var} {k kl kr : Constraint}
  {t u y z : TypeId} {o : Origin} {row : Ty}

/-- A resolved variable can only come from an unbound class. In
particular, the input type itself is a reference to that class. -/
theorem Resolves.open_input (head : Resolves nodes a t u)
    (hit : nodes[u.index]? = some (.infer x.index)) :
    ∃ v constraint, nodes[t.index]? = some (.infer v.index) ∧ Free a v x constraint := by
  cases head with
  | concrete row plain | bound _ _ _ row plain =>
    exact False.elim (Concrete.ne ⟨_, row, plain⟩ hit)
  | @unbound _ v q _ o k row path slot _ back =>
    have eq : q = x := congrArg Var.mk (Ty.infer.inj (Option.some.inj (back.symm.trans hit)))
    subst q
    exact ⟨v, k, row, _, o, path, slot⟩

/-- References that already resolved to concrete heads are unaffected
by the new assignment. -/
theorem Installs.keep_concrete (put : Installs a b r t) (free : Free a r r k)
    (head : Resolves nodes a u y) (plain : Concrete nodes y) : Resolves nodes b u y := by
  cases head with
  | concrete hit shape => exact .concrete hit shape
  | unbound _ _ _ _ back => exact False.elim (plain.ne back)
  | @bound _ _ q _ _ hit path slot row shape =>
    obtain ⟨_, kept⟩ := put.classes.paths path
    have ne : r ≠ q := by
      rintro rfl
      obtain ⟨_, _, _, prior⟩ := free
      rw [prior] at slot
      cases Option.some.inj slot
    exact .bound hit kept ((put.other (Var.index_ne ne) rfl).mpr slot) row shape

/-- Both former classes resolve to the same canonical identity.
This also covers a no-op union inside one class. -/
theorem Merged.common (merge : Merged nodes a b l r kl kr) :
    ∃ out, ∀ {x : Var} {q : Var} {constraint : Constraint} {ty : TypeId},
      q = l ∨ q = r → Free a x q constraint → nodes[ty.index]? = some (.infer x.index) →
      Resolves nodes b ty out := by
  obtain ⟨w, _, _, _, which, _, win, classes⟩ := merge.result
  have root : Root b.table.rows.slots w := ⟨_, win, rfl⟩
  obtain ⟨out, name, back⟩ := merge.ready.canonical w root.valid
  refine ⟨out, ?_⟩
  intro x q constraint ty member free hit
  obtain ⟨_, _, path, _⟩ := free
  obtain ⟨_, kept⟩ := classes.paths path
  rw [identify, ite_eq_left member] at kept
  exact .unbound hit kept win name back

/-- A successful call solves the requested equation. The target id
and every old alias of the variable have the same head afterwards. -/
theorem Binding.solved (proof : Binding nodes a r k t (.ok ()) b) (free : Free a r r k) :
    ∃ out, Resolves nodes b t out ∧ ∀ {x : Var} {ty : TypeId}, Free a x r k →
      nodes[ty.index]? = some (.infer x.index) → Resolves nodes b ty out := by
  cases proof with
  | bound head plain _ put =>
    exact ⟨_, put.keep_concrete free head plain, fun h hit => put.resolves plain h hit⟩
  | merge head hit _ merge =>
    obtain ⟨_, _, row, right⟩ := head.open_input hit
    obtain ⟨out, both⟩ := Merged.common merge
    exact ⟨out, both (.inr rfl) right row, fun left atLeft => both (.inl rfl) left atLeft⟩

/-- On a concrete target, a cycle is the sole possible failure and
the test is complete for the proposed write. -/
theorem Binding.cycle_iff {answer : Except UnifyErr Unit} (proof : Binding nodes a r k t answer b)
    (valid : Ready nodes a) (ranks : Ranked a) (free : Free a r r k) (wf : Acyclic nodes a)
    (head : Resolves nodes a t u) (concrete : Concrete nodes u) :
    answer = .error (.cycle r u) ↔ ¬ Acyclic nodes (a.install r u) := by
  have put := Arena.installs ranks free u
  cases proof with
  | missing outside => exact False.elim (Nat.not_lt.mpr outside head.input)
  | merge other hit =>
    obtain rfl := other.unique valid head
    exact False.elim (concrete.ne hit)
  | cycle other _ mention =>
    obtain rfl := other.unique valid head
    exact iff_of_true rfl (put.impossible free mention)
  | bound other _ absent =>
    obtain rfl := other.unique valid head
    exact iff_of_false (by intro h; cases h) (fun denied => denied (put.acyclic valid free wf absent))

end Blood.Compiler.Infer
