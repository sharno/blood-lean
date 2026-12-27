import Blood.Compiler.Ownership.Machine

/-! A physical frame property. Bookkeeping can invalidate other loans
when a slot changes. An incoming scalar, owner or forwarded loan is
immune to that revocation, so changing it requires an actual write. -/
namespace Blood.Compiler.Ownership

variable {α : Type} {b : Body} {s t u : Store α} {p q : Place}
  {v w old : Cell α} {f : Place → Bool} {l : Lender} {ids : List Nat}
variable {i : Nat} {op : Op}

/-- The value can only disappear if its own slot is touched. -/
def Stable (v : Cell α) : Prop := ∀ f, v.revoke f = v

theorem initial_stable (b : Body) (names : Place → α) (p : Place) :
    Stable (b.initialCell names p) := by
  intro f
  unfold Body.initialCell
  cases b.typeOf p with
  | none => rfl
  | some ty => cases ty <;> rfl

theorem start_lookup (b : Body) (names : Place → α) (param : p ∈ b.parameters) :
    (b.start names).lookup p = some (b.initialCell names p) := by
  have inputs (ps : List Place) (mem : p ∈ ps) :
      (ps.map fun q => (q, b.initialCell names q)).lookup p = some (b.initialCell names p) := by
    induction ps with
    | nil => contradiction
    | cons q ps ih =>
      by_cases same : p = q
      · subst q; simp
      · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr same,
          ih ((List.mem_cons.mp mem).resolve_left same)]
  exact List.IsPrefix.lookup_eq_some ⟨_, (List.append_assoc ..).symm⟩ (inputs b.parameters param)

/-- An operation may write the slot itself or end the whole enclosing
local. This is defined using its operand syntax, not the summary. -/
def Writes (op : Op) (p : Place) : Prop :=
  ∃ q, (⟨.change, q⟩ : Touch) ∈ op.touches ∧ q.root = p.root ∧ q.steps <+: p.steps

theorem Writes.here (hit : (⟨.change, p⟩ : Touch) ∈ op.touches) : Writes op p :=
  ⟨p, hit, rfl, List.prefix_refl _⟩

theorem Written.stable (write : Written s t q w) (diff : p ≠ q)
    (fixed : Stable v) (prior : s.lookup p = some v) : t.lookup p = some v := by
  rw [write, ite_eq_right diff, prior, Option.map_some, fixed]

theorem local_temp (localSlot : p.root = .local i) (j : Nat) : p ≠ temp j := by
  intro same
  rw [same] at localSlot
  contradiction

theorem move_stable {src dst : Place} (fixed : Stable v) (prior : s.lookup p = some v)
    (fromOther : p ≠ src) (toOther : p ≠ dst)
    (ran : Store.move src dst s = some t) : t.lookup p = some v := by
  obtain ⟨⟨_, _⟩, took, put⟩ := Option.bind_eq_some_iff.mp ran
  exact (put_lookup put).stable toOther fixed ((take_lookup took).2.2.stable fromOther fixed prior)

theorem read_stable {site : Site} {dst : Nat} (fixed : Stable v) (prior : s.lookup p = some v)
    (localSlot : p.root = .local i) (no : ¬ Writes (.read dst site) p)
    (ran : Store.read site (temp dst) s = some t) : t.lookup p = some v := by
  rw [Store.read] at ran
  split at ran
  · rename_i take
    have diff : p ≠ site.place := by
      intro same
      exact no (.here (by simp [Op.touches, Site.touches, take, same]))
    exact move_stable fixed prior diff (local_temp localSlot dst) ran
  · contradiction
  all_goals
    obtain ⟨cell, _, put⟩ := Option.bind_eq_some_iff.mp ran
    cases cell with
    | hole => contradiction
    | bits | loan | «package» =>
      exact (put_lookup put).stable (local_temp localSlot dst) fixed prior
    | owner =>
      simp only at put
      split at put <;> try contradiction
      exact (put_lookup put).stable (local_temp localSlot dst) fixed prior

/-- No instruction can change an untouched initial parameter cell.
The proof covers moves through holes and simultaneous field clearing. -/
theorem execute_stable (fixed : Stable v) (prior : s.lookup p = some v)
    (localSlot : p.root = .local i) (no : ¬ Writes op p)
    (ran : Compiler.execute op s = some t) : t.lookup p = some v := by
  unfold Compiler.execute at ran
  split at ran
  case isFalse => contradiction
  cases op with
  | read => exact read_stable fixed prior localSlot no ran
  | fill dst src =>
    have diff : p ≠ dst := fun eq => no (.here (by simp [Op.touches, eq]))
    exact move_stable fixed prior (local_temp localSlot src) diff ran
  | make dst | intrinsic dst =>
    obtain ⟨_, _, put⟩ := Option.bind_eq_some_iff.mp ran
    exact (put_lookup put).stable (local_temp localSlot dst) fixed prior
  | pure dst =>
    rw [Compiler.transfer] at ran
    split at ran <;> try contradiction
    exact (put_lookup ran).stable (local_temp localSlot dst) fixed prior
  | scopeEnd ids =>
    have alive : i ∉ ids := fun dead =>
      no ⟨slot i, List.mem_map.mpr ⟨i, dead, rfl⟩, localSlot.symm, List.nil_prefix⟩
    rw [scope_lookup (ids := ids) ran, prior]
    simp [ending, localSlot, alive]
    exact fixed _
  | call | bind | closure | invoke | enter | leave => contradiction

end Blood.Compiler.Ownership
