import Blood.Compiler.BIR.Stores.Execute

namespace Blood.Compiler.BIR.Stores
open Prove.Source.Typed (Verdict)

variable {s : Store} {slots : List UInt32} {flags : List UInt8}

/-- A nonempty projection has a final type, independent of root lookup. -/
theorem Place.indexed_ty {p : Place} (hit : p.steps.any isIndex = true) (slots : List UInt32) :
    ∃ t, p.ty slots = some t := by
  have nonempty : p.steps ≠ [] := by
    intro h
    simp [h] at hit
  exact ⟨hopTy (p.steps.getLast nonempty), by
    simp [Place.ty, List.getLast?_eq_some_getLast nonempty]⟩

/-- A store cannot lose its result by reading past an empty table. -/
theorem Store.total (s : Store) (slots : List UInt32) (flags : List UInt8) :
    ∃ result, s.judge slots flags = some result := by
  cases hit : s.place.steps.any isIndex with
  | false => exact ⟨.passed, by simp [judge, hit]⟩
  | true =>
    obtain ⟨t, h⟩ := Place.indexed_ty hit slots
    by_cases out : s.place.root.toNat ≥ slots.length
    · exact ⟨.failed (s.fault .dimensions), by simp [judge, hit, out]⟩
    · exact ⟨classify s.fault (kind flags t), by simp [judge, hit, out, h]⟩

/-- The missing-entry default cannot be confused with a linear destination. -/
theorem linear_iff {t : UInt32} :
    kind flags t = 1 ↔ flags[t.toNat]? = some 1 := by
  simp [kind, Option.getD_eq_iff]

/-- Every and only linear indexed store with an in-range root yields this
error. The antecedent contains no ownership note and no refill decision. -/
theorem Store.occupied_iff :
    s.judge slots flags = some (.failed (s.fault .fillOccupied)) ↔
    s.place.steps.any isIndex = true ∧ s.place.root.toNat < slots.length ∧
      ∃ t, s.place.ty slots = some t ∧ flags[t.toNat]? = some 1 := by
  cases hit : s.place.steps.any isIndex with
  | false => simp [judge, hit]
  | true =>
    obtain ⟨t, h⟩ := Place.indexed_ty hit slots
    by_cases out : s.place.root.toNat ≥ slots.length
    · simp [judge, hit, out, Nat.not_lt.mpr out, fault]
    · simp [judge, hit, out, Nat.lt_of_not_ge out, h, classify, linear_iff, fault]
      split <;> simp_all

/-- The type and bounds of the root are separate checks. -/
theorem Store.dimensions_iff :
    s.judge slots flags = some (.failed (s.fault .dimensions)) ↔
    s.place.steps.any isIndex = true ∧ (s.place.root.toNat ≥ slots.length ∨
      ∃ t, s.place.ty slots = some t ∧ flags[t.toNat]? = some 2) := by
  cases hit : s.place.steps.any isIndex with
  | false => simp [judge, hit]
  | true =>
    obtain ⟨t, h⟩ := Place.indexed_ty hit slots
    by_cases out : s.place.root.toNat ≥ slots.length
    · simp [judge, hit, out]
    · simp [judge, hit, out, h, classify, kind, fault, Option.getD_eq_iff]
      split <;> simp_all

/-- The exact diagnostic can be read without computing the proof term. -/
def Snapshot.replay (a : Snapshot) : Option Result :=
  a.stores.foldlM (fun result s => match result with
    | .passed => s.judge a.slots a.flags
    | .failed e => some (.failed e)) .passed

end Blood.Compiler.BIR.Stores
