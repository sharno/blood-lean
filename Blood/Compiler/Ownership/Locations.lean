import Blood.Compiler.Exits

/-! Effects of a single storage operation at each possible address.
This part does not require a valid graph, a static checker or unique
places. In particular revocation applies to the cell being inserted. -/
namespace Blood.Compiler.Ownership

variable {α : Type} {b : Body} {s t u : Store α} {p q : Place}
  {v w old : Cell α} {f : Place → Bool} {l : Lender} {ids : List Nat}

/-- The first slot with the requested address is the one that changed. -/
theorem exchange_lookup (ok : Store.exchange p v s = some (old, t)) :
    s.lookup p = some old ∧ ∀ q, t.lookup q = if q = p then some v else s.lookup q := by
  induction s generalizing t with
  | nil => contradiction
  | cons entry rest ih =>
    obtain ⟨r, cell⟩ := entry
    rw [Store.exchange] at ok
    split at ok
    · rename_i eq
      subst r
      cases ok
      exact ⟨List.lookup_cons_self, fun q => by
        by_cases same : q = p
        · subst q; simp
        · simp [List.lookup_cons, same, beq_eq_false_iff_ne.mpr same]⟩
    · rename_i diff
      obtain ⟨⟨found, tail⟩, changed, result⟩ := Option.map_eq_some_iff.mp ok
      cases result
      obtain ⟨previous, next⟩ := ih changed
      refine ⟨by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm diff), previous], ?_⟩
      intro q
      by_cases same : q = r
      · subst q; simp [diff]
      · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr same, next]

/-- Revocation preserves addresses, including holes. -/
theorem revoke_lookup (f : Place → Bool) (s : Store α) (p : Place) :
    (Store.revoke f s).lookup p = (s.lookup p).map (Cell.revoke f) := by
  induction s with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨q, cell⟩ := entry
    change ((q, cell.revoke f) :: Store.revoke f rest).lookup p = _
    simp only [List.lookup_cons, ih]
    split <;> rfl

/-- The observable replacement, followed by revoking every direct
loan or package containing the address. -/
def Written (s t : Store α) (p : Place) (v : Cell α) : Prop :=
  ∀ q, t.lookup q =
    (if q = p then some v else s.lookup q).map (Cell.revoke (· == p))

theorem take_lookup (ok : Store.take p s = some (v, t)) :
    s.lookup p = some v ∧ v.present = true ∧ Written s t p .hole := by
  obtain ⟨⟨old, rest⟩, changed, more⟩ := Option.bind_eq_some_iff.mp ok
  simp only at more
  split at more <;> try contradiction
  rename_i present
  cases more
  obtain ⟨prev, next⟩ := exchange_lookup changed
  exact ⟨prev, present, fun q => by rw [revoke_lookup, next]⟩

theorem put_lookup (ok : Store.put p v s = some t) : Written s t p v := by
  obtain ⟨⟨old, rest⟩, changed, more⟩ := Option.bind_eq_some_iff.mp ok
  simp only at more
  split at more <;> try contradiction
  cases more
  intro q
  rw [revoke_lookup, (exchange_lookup changed).2]

/-- A scope exit clears every ending local, including all its
projections, and invalidates every loan into those same roots. -/
theorem scope_lookup (ok : Store.scopeEnd ids s = some t) (p : Place) :
    t.lookup p = (s.lookup p).map
      (fun v => if ending ids p then .hole else v.revoke (ending ids)) := by
  induction s generalizing t with
  | nil => cases ok; rfl
  | cons entry rest ih =>
    obtain ⟨q, cell⟩ := entry
    rw [Store.scopeEnd] at ok
    obtain ⟨tail, ran, done⟩ := Option.bind_eq_some_iff.mp ok
    split at done
    · rename_i dead
      split at done <;> try contradiction
      cases done
      by_cases same : p = q
      · subst p; simp [dead]
      · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr same, ih ran]
    · rename_i alive
      cases done
      by_cases same : p = q
      · subst p; simp [alive]
      · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr same, ih ran]

end Blood.Compiler.Ownership
