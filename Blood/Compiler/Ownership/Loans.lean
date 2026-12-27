import Blood.Compiler.Ownership.Locations

namespace Blood.Compiler.Ownership

variable {α : Type} {b : Body} {s t u : Store α} {p q : Place}
  {v w old : Cell α} {f : Place → Bool} {l : Lender} {ids : List Nat}

/-- A direct lender is an initialized scalar or a live owner. Borrowing
an incoming handle is modeled by forwarding its external lender. -/
inductive Anchor : Cell α → Prop where
  /-- Stable scalar storage. -/
  | bits : Anchor .bits
  /-- A particular, still present owner. -/
  | owner (id : α) : Anchor (.owner id)

/-- Every available loan is backed by storage now, or was handed in
by the caller. A callee register cannot manufacture a held lender. -/
inductive Backed (b : Body) (s : Store α) : Lender → Prop where
  /-- The lender is in the current store. -/
  | direct {p : Place} {v : Cell α} (hit : s.lookup p = some v) (active : Anchor v) :
      Backed b s (.storage p)
  /-- Forwarding a handle is independent of subsequent changes to its slot. -/
  | external {p : Place} (input : p ∈ b.parameters)
      (handed : b.input.lookup p = some (.loan (.held p))) : Backed b s (.held p)

/-- All lenders retained in a cell. A package can have several. -/
def loans : Cell α → List Lender
  | .loan lender => [lender]
  | .package _ sources => sources
  | .hole | .bits | .owner _ => []

/-- Interpret the cell in the current store, even while in transit. -/
def Valid (b : Body) (s : Store α) (v : Cell α) : Prop :=
  ∀ lender ∈ loans v, Backed b s lender

/-- No visible cell contains a dangling shared reference. -/
def Safe (b : Body) (s : Store α) : Prop :=
  ∀ ⦃p v⦄, s.lookup p = some v → Valid b s v

theorem Anchor.clear (anchor : Anchor v) : loans v = [] := by cases anchor <;> rfl

theorem Anchor.fixed (anchor : Anchor v) (f : Place → Bool) : v.revoke f = v := by
  cases anchor <;> rfl

theorem Anchor.present (anchor : Anchor v) : v.present = true := by cases anchor <;> rfl

theorem Valid.bits : Valid b s .bits := by simp [Valid, loans]
theorem Valid.hole : Valid b s .hole := by simp [Valid, loans]
theorem Valid.loan (live : Backed b s l) : Valid b s (.loan l) := by simp [Valid, loans, live]

theorem Valid.source (active : Valid b s (.loan l)) : Backed b s l :=
  active l (List.mem_singleton_self _)

theorem Safe.fetch (safe : Safe b s) (hit : Store.fetch p s = some v) : Valid b s v :=
  safe (Option.filter_eq_some_iff.mp hit).1

private theorem lookup_member (hit : s.lookup p = some v) : (p, v) ∈ s := by
  obtain ⟨before, after, rfl, _⟩ := List.lookup_eq_some_iff.mp hit
  exact List.mem_append_right _ (List.mem_cons_self ..)

theorem start_shape (names : Place → α) (hit : (b.start names).lookup q = some v) :
    (q ∈ b.parameters ∧ v = b.initialCell names q) ∨ v = .hole := by
  have mem := lookup_member hit
  simp only [Body.start, List.mem_append, List.mem_map, Prod.mk.injEq] at mem
  rcases mem with (⟨_, param, rfl, rfl⟩ | ⟨_, _, _, rfl⟩) | ⟨_, _, _, rfl⟩
  · exact .inl ⟨param, rfl⟩
  · exact .inr rfl
  · exact .inr rfl

/-- At entry every direct loan must still be created. -/
theorem no_initial_borrow (names : Place → α) (hit : (b.start names).lookup q = some v) :
    .storage p ∉ loans v := by
  rcases start_shape names hit with ⟨_, rfl⟩ | rfl
  · unfold Body.initialCell
    cases b.typeOf q with
    | none => simp [loans]
    | some ty => cases ty <;> simp [loans]
  · simp [loans]

/-- All initial loans originate in the parameter table, independently
of the choice of identifiers for incoming owners. -/
theorem initial (b : Body) (names : Place → α) : Safe b (b.start names) := by
  intro q v hit
  rcases start_shape names hit with ⟨param, rfl⟩ | rfl
  · have input : b.input.lookup q = some (b.initialCell names q).erase := by
      rw [← start_erase b names, lookup_erase, hit]
      rfl
    unfold Body.initialCell at input ⊢
    cases ty : b.typeOf q with
    | none => exact .hole
    | some row =>
      cases row <;> try exact .hole
      all_goals try exact .bits
      all_goals try exact fun _ h => False.elim (List.not_mem_nil h)
      all_goals
        rw [ty] at input
        exact .loan (.external param input)
  · exact .hole

/-- Precisely the direct dependencies of affected storage disappear.
Packages are invalidated as a whole if any component is revoked. -/
theorem survives_revoke (mem : l ∈ loans (v.revoke f)) :
    l ∈ loans v ∧ l.affected f = false := by
  cases v with
  | hole | bits | owner => contradiction
  | loan lender =>
    cases lender with
    | storage p =>
      rw [Cell.revoke] at mem
      split at mem
      · contradiction
      · rename_i kept
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨List.mem_singleton_self _, Bool.eq_false_iff.mpr kept⟩
    | held p =>
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨List.mem_singleton_self _, rfl⟩
  | «package» shape sources =>
    rw [Cell.revoke] at mem
    split at mem
    · contradiction
    · rename_i kept
      exact ⟨mem, Bool.eq_false_iff.mpr fun bad =>
        kept (List.any_eq_true.mpr ⟨l, mem, bad⟩)⟩

/-- Lenders not affected by an operation still point to the same
contents. An affected slot can be immediately refilled. -/
def Preserves (s t : Store α) (f : Place → Bool) : Prop :=
  ∀ q, f q = false → ∀ {v}, Anchor v → s.lookup q = some v → t.lookup q = some v

theorem Backed.keep (live : Backed b s l) (same : Preserves s t f)
    (unaffected : l.affected f = false) : Backed b t l := by
  cases live with
  | direct hit anchor => exact .direct (same _ unaffected anchor hit) anchor
  | external input handed => exact .external input handed

theorem Valid.revoke (valid : Valid b s v) (same : Preserves s t f) :
    Valid b t (v.revoke f) := by
  intro lender mem
  obtain ⟨prior, unaffected⟩ := survives_revoke mem
  exact (valid lender prior).keep same unaffected

end Blood.Compiler.Ownership
