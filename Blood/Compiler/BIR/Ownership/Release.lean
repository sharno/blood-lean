import Blood.Compiler.BIR.Ownership.Safety

namespace Blood.Compiler.BIR.Ownership
open Blood.Compiler.BIR.Wire (Bytes)
open Compiler.Ownership (Subject Duties beginState advance standalone Reached Sound Discharged)
open Cleanup (State)
open Compiler.Ownership (Borrowed Stable Written loans take_lookup put_lookup)

/-- Outside the two private registers used to interpret destruction. -/
def Visible (f : Storage) (q : Place) : Prop :=
  q ≠ temp f.fn.code.regs.length ∧ q ≠ temp (f.fn.code.regs.length + 1)

/-- Precise result of the destruction portion of a physical write. -/
structure Released (f : Storage) (p : Place) (s t : State) (old : Place) : Prop where
  /-- The destroyed identity was in the destination before the store. -/
  source : s.store.lookup p = some (.owner old)
  /-- The intermediate destination really is a vacancy. -/
  empty : t.store.lookup p = some .hole
  /-- Exactly one destruction, in the observed mask context. -/
  recorded : t.history = ⟨old, s.mode⟩ :: s.history
  /-- No mask is changed by a built-in string drop. -/
  masks : t.masks = s.masks
  /-- No outstanding direct loan of the old value remains usable. -/
  invalidated : ¬ Borrowed t.store p
  /-- A value that depended on the old location was revoked. -/
  revoked : ∀ {q value}, Visible f q → q ≠ p → s.store.lookup q = some value →
    .storage p ∈ loans value → t.store.lookup q = some .hole
  /-- A surviving owner was already present before the drop. -/
  prior : ∀ {q token}, Visible f q → q ≠ p → t.store.lookup q = some (.owner token) →
    s.store.lookup q = some (.owner token)
  /-- Independent stable values survive. -/
  unchanged : ∀ {q value}, Visible f q → q ≠ p → Stable value →
    s.store.lookup q = some value → t.store.lookup q = some value

variable {f : Storage} {s t u : State} {p q token : Place} {value : Cell Place}
  {src : Nat} {r : Wire.Id .reg} {id : Wire.Id .slot}

private theorem owner_of_revoke {g : Place → Bool}
    (got : value.revoke g = .owner token) : value = .owner token := by
  cases value with
  | loan lender => cases lender with
    | held => contradiction
    | storage =>
      simp only [Cell.revoke] at got
      split at got <;> contradiction
  | «package» =>
    simp only [Cell.revoke] at got
    split at got <;> contradiction
  | bits | hole => contradiction
  | owner => exact got

private theorem prior_owner {before after : Store Place}
    (changed : Written before after p value) (diff : q ≠ p)
    (hit : after.lookup q = some (.owner token)) : before.lookup q = some (.owner token) := by
  rw [changed, ite_eq_right diff] at hit
  obtain ⟨_, old, kept⟩ := Option.map_eq_some_iff.mp hit
  exact old.trans (congrArg some (owner_of_revoke kept))

private theorem removed {src dst : Nat}
    (ok : Cleanup.step (.consume dst src) s = some t) :
    ∃ owner rest, Store.take (temp src) s.store = some (.owner owner, rest) ∧
      Store.put (temp dst) .bits rest = some t.store ∧
      t.history = ⟨owner, s.mode⟩ :: s.history ∧ t.masks = s.masks := by
  obtain ⟨⟨v, rest⟩, took, more⟩ := Option.bind_eq_some_iff.mp ok
  cases v <;> try contradiction
  obtain ⟨_, put, result⟩ := Option.bind_eq_some_iff.mp more
  cases result
  exact ⟨_, _, took, put, rfl, rfl⟩

private theorem staged {dst : Nat}
    (did : perform s (.read dst ⟨p, .move, .take⟩) = some u) :
    ∃ v rest, Store.take p s.store = some (v, rest) ∧
      Store.put (temp dst) v rest = some u.store ∧ u.history = s.history ∧ u.masks = s.masks := by
  obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp did
  unfold Compiler.execute at ran
  split at ran <;> try contradiction
  change Store.move p (temp dst) s.store = some _ at ran
  obtain ⟨⟨_, _⟩, take, put⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨_, _, take, put, rfl, rfl⟩

/-- Destruction is an actual take followed by a consume, with both
private registers hidden from ordinary code. -/
theorem release (visible : Visible f p)
    (ok : (f.release p).foldlM perform s = some t) : ∃ old, Released f p s t old := by
  simp only [Storage.release, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind,
    Option.pure_def] at ok
  obtain ⟨mid, first, next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, last, done⟩ := Option.bind_eq_some_iff.mp next
  cases done
  obtain ⟨v, rest, take, put, same, masks⟩ := staged first
  obtain ⟨old, after, consumed, unit, recorded, restored⟩ :=
    removed (src := f.fn.code.regs.length) (dst := f.fn.code.regs.length + 1) (s := mid) last
  obtain ⟨got, _, cleared⟩ := take_lookup consumed
  have inserted := put_lookup put
  rw [inserted, ite_eq_left rfl, Option.map_some] at got
  have eq := owner_of_revoke (Option.some.inj got)
  subst v
  obtain ⟨prior, _, hole⟩ := take_lookup take
  have finished := put_lookup unit
  have keep {x : Place} {cell : Cell Place} (seen : Visible f x) (stable : Stable cell)
      (hit : rest.lookup x = some cell) : t.store.lookup x = some cell :=
    finished.stable seen.2 stable (cleared.stable seen.1 stable (inserted.stable seen.1 stable hit))
  refine ⟨old, prior, keep visible (fun _ => rfl) ?_, ?_, restored.trans masks, ?_, ?_, ?_, ?_⟩
  · rw [hole, ite_eq_left rfl]; rfl
  · rw [recorded, same]
    simp [Cleanup.State.mode, masks]
  · intro live
    have midLoan := (live.written finished).2.resolve_right (by simp [loans])
    have oldLoan := (midLoan.written cleared).2.resolve_right (by simp [loans])
    exact hole.invalidates ((oldLoan.written inserted).2.resolve_right (by simp [loans]))
  · intro x cell seen diff hit borrowed
    exact keep seen (fun _ => rfl) (hole.revokes diff hit borrowed)
  · intro x new seen diff hit
    exact prior_owner hole diff (prior_owner inserted seen.1
      (prior_owner cleared seen.1 (prior_owner finished seen.2 hit)))
  · intro x cell seen diff stable hit
    exact keep seen stable (hole.stable diff stable hit)

end Blood.Compiler.BIR.Ownership
