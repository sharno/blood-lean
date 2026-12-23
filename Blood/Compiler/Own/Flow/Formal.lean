import Blood.Compiler.Own.Flow.Climb

namespace Blood.Compiler.Own.Flow
open Overlap (Key)
open Raw (State)
open Intern (atId PathKey key base)

/-- How the loan uses the final path component. -/
inductive Access where
  /-- Borrow the value. Its own handle can forward a lender. -/
  | value
  /-- Borrow the slot's address. Only a strict ancestor can forward. -/
  | slot

/-- The source-level slot_addr flag. -/
def Access.slotAddr : Access → Bool
  | .value => false
  | .slot => true

/-- The terminal path is checked only on a value loan. -/
def selfHeld (d : Domains) (i : Id) : Access → Bool
  | .value => Test.reference.accept (d.handle i)
  | .slot => false

/-- Read-only lookup of a parameter. Missing keys mean no
forwarding. An invalid tree read is an interpreter failure. -/
def held (d : Domains) (input : UInt32) (xs : List Key) (access : Access) : Option Bool := do
  let some path := locate d.tree input.toNat xs | return false
  if selfHeld d path access then return true
  behind d .reference path

/-- Forwardability as a statement about actual stored addresses,
without invoking the lookup or walking any parent pointers. -/
def Forwards (d : Domains) (input : UInt32) (xs : List Key) (access : Access) : Prop :=
  ∃ (i : Id) (p : Raw.Path), d.tree.paths[i.index]? = some p ∧
    p.addr = ⟨.local input.toNat, xs⟩ ∧
    (selfHeld d i access = true ∨ Above d .reference p.addr)

variable {d : Domains} {i : Id} {input : UInt32} {xs : List Key}

theorem stored_param (ok : Ready d.tree) :
    locate d.tree input.toNat xs = some i ↔
      ∃ p : Raw.Path, d.tree.paths[i.index]? = some p ∧ p.addr = ⟨.local input.toNat, xs⟩ := by
  rw [ok.locate_exact]
  constructor
  · intro h
    obtain ⟨p, read, same⟩ := physical h
    obtain ⟨root, steps⟩ := PathKey.mk.inj same
    have r : p.addr.root = .local input.toNat := by
      cases h : p.addr.root <;> simp [h, base] at root ⊢
      exact root
    exact ⟨p, read, congr (congrArg Address.mk r) steps⟩
  · rintro ⟨p, row, eq⟩
    have found := ok.row row
    rw [eq] at found
    exact found

theorem held_exact (ok : Ready d.tree) (input : UInt32) (xs : List Key) (access : Access) :
    ∃ yes, held d input xs access = some yes ∧ (yes = true ↔ Forwards d input xs access) := by
  unfold held
  cases found : locate d.tree input.toNat xs with
  | none =>
    refine ⟨false, rfl, iff_of_false (by decide) ?_⟩
    rintro ⟨i, p, row, same, _⟩
    have yes := (stored_param (i := i) ok).mpr ⟨p, row, same⟩
    rw [found] at yes
    contradiction
  | some i =>
    obtain ⟨p, row, keyEq⟩ := (stored_param ok).mp found
    have equivalent : Forwards d input xs access ↔
        selfHeld d i access = true ∨ Above d .reference p.addr := by
      constructor
      · rintro ⟨j, q, hit, qeq, h⟩
        obtain rfl := same_id ok row hit (keyEq.trans qeq.symm)
        rw [keyEq, ← qeq]
        exact h
      · exact fun h => ⟨i, p, row, keyEq, h⟩
    obtain ⟨yes, run, spec⟩ := behind_exact ok .reference row
    rw [equivalent]
    cases flag : selfHeld d i access
    · exact ⟨yes, by simpa [flag], by simpa⟩
    · exact ⟨true, by simp [flag], by simp⟩

theorem slot_implies_value (h : Forwards d input xs .slot) : Forwards d input xs .value := by
  obtain ⟨i, p, row, eq, self | ancestor⟩ := h
  · contradiction
  · exact ⟨i, p, row, eq, .inr ancestor⟩

/-- Writable reborrows always keep the storage lender exclusive. -/
def origin (d : Domains) (kind : LoanKind) (input : UInt32) (xs : List Key)
    (access : Access) : Option Source := do
  if kind = .view then
    if ← held d input xs access then return .held input.toNat xs
  return .storage input.toNat xs

theorem origin_exact (ok : Ready d.tree) (kind : LoanKind) (input : UInt32)
    (xs : List Key) (access : Access) :
    (origin d kind input xs access = some (.held input.toNat xs) ↔
      kind = .view ∧ Forwards d input xs access) ∧
    (origin d kind input xs access = some (.storage input.toNat xs) ↔
      kind = .mut ∨ ¬ Forwards d input xs access) := by
  obtain ⟨yes, run, eq⟩ := held_exact ok input xs access
  cases kind <;> cases yes <;> simp [origin, run, ← eq]

end Blood.Compiler.Own.Flow
