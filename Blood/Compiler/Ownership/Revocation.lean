import Blood.Compiler.Ownership.Transfer

namespace Blood.Compiler.Ownership

variable {α : Type} {b : Body} {s t u : Store α} {p q : Place}
  {v w old : Cell α} {f : Place → Bool} {l : Lender} {ids : List Nat}

/-- A direct loan in any slot, possibly inside a package. -/
def Borrowed (s : Store α) (p : Place) : Prop :=
  ∃ q v, s.lookup q = some v ∧ .storage p ∈ loans v

theorem Borrowed.anchor (live : Borrowed s p) (safe : Safe b s) :
    ∃ v, s.lookup p = some v ∧ Anchor v := by
  obtain ⟨_, _, hit, mem⟩ := live
  cases safe hit _ mem with
  | direct found anchor => exact ⟨_, found, anchor⟩

theorem Borrowed.fetch (hit : Store.fetch q s = some v) (mem : .storage p ∈ loans v) :
    Borrowed s p := ⟨_, _, (Option.filter_eq_some_iff.mp hit).1, mem⟩

/-- Any affected component invalidates the entire containing value. -/
theorem revoke_hole (mem : .storage p ∈ loans v) (affected : f p = true) : v.revoke f = .hole := by
  cases v with
  | bits | owner | hole => contradiction
  | loan source =>
    obtain rfl := List.mem_singleton.mp mem
    simp [Cell.revoke, affected]
  | «package» shape sources =>
    have any : sources.any (Lender.affected f) = true :=
      List.any_eq_true.mpr ⟨.storage p, mem, affected⟩
    simp [Cell.revoke, any]

/-- After a write there cannot be a direct loan of the destination,
including in the new value itself. All other loans came either from
the old store or from the right-hand side. -/
theorem Borrowed.written (live : Borrowed t p) (write : Written s t q v) :
    p ≠ q ∧ (Borrowed s p ∨ .storage p ∈ loans v) := by
  obtain ⟨r, w, hit, mem⟩ := live
  rw [write] at hit
  obtain ⟨before, prior, rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨old, remains⟩ := survives_revoke mem
  refine ⟨beq_eq_false_iff_ne.mp remains, ?_⟩
  split at prior
  · cases prior; exact .inr old
  · exact .inl ⟨_, _, prior, old⟩

theorem Written.invalidates (write : Written s t p v) : ¬ Borrowed t p :=
  fun live => (live.written write).1 rfl

theorem Written.revokes (write : Written s t p w) (other : q ≠ p)
    (hit : s.lookup q = some v) (mem : .storage p ∈ loans v) :
    t.lookup q = some .hole := by
  rw [write, ite_eq_right other, hit, Option.map_some, revoke_hole (f := (· == p)) mem (beq_self_eq_true _)]

/-- Moving a value out and replacing it, even with the identical owner,
cannot make an old view in a different slot usable again. -/
theorem no_resurrection (took : Store.take p s = some (w, t)) (refill : Store.put p old t = some u)
    (other : q ≠ p) (hit : s.lookup q = some v) (mem : .storage p ∈ loans v) :
    t.lookup q = some .hole ∧ u.lookup q = some .hole ∧ Store.fetch q u = none ∧ ¬ Borrowed u p := by
  have gone := (take_lookup took).2.2.revokes other hit mem
  have write := put_lookup refill
  have empty : u.lookup q = some .hole := by rw [write, ite_eq_right other, gone]; rfl
  exact ⟨gone, empty, by rw [Store.fetch, empty]; rfl, write.invalidates⟩

theorem Borrowed.taken (live : Borrowed t p) (took : Store.take q s = some (v, t)) :
    p ≠ q ∧ Borrowed s p := by
  obtain ⟨apart, old | absent⟩ := live.written (take_lookup took).2.2
  · exact ⟨apart, old⟩
  · contradiction

/-- Even a loan that moved in the operand itself was already present
before the move. Its lender is distinct from both endpoints. -/
theorem Borrowed.moved {dst : Place} (live : Borrowed t p) (safe : Safe b s)
    (moved : Store.move q dst s = some t) :
    p ≠ q ∧ p ≠ dst ∧ Borrowed s p := by
  obtain ⟨⟨cell, rest⟩, took, put⟩ := Option.bind_eq_some_iff.mp moved
  obtain ⟨other, prior | inside⟩ := live.written (put_lookup put)
  · obtain ⟨diff, prev⟩ := prior.taken took
    exact ⟨diff, other, prev⟩
  · have hit := (take_lookup took).1
    refine ⟨?_, other, _, _, hit, inside⟩
    intro same
    subst q
    cases safe hit _ inside with
    | direct held active =>
      cases hit.symm.trans held
      rw [active.clear] at inside
      contradiction

theorem Borrowed.ending (live : Borrowed t p) (ended : Store.scopeEnd ids s = some t) :
    Compiler.ending ids p = false ∧ Borrowed s p := by
  obtain ⟨r, _, hit, mem⟩ := live
  rw [scope_lookup ended] at hit
  obtain ⟨_, prev, rfl⟩ := Option.map_eq_some_iff.mp hit
  split at mem <;> try contradiction
  obtain ⟨old, remains⟩ := survives_revoke mem
  exact ⟨remains, _, _, prev, old⟩

end Blood.Compiler.Ownership
