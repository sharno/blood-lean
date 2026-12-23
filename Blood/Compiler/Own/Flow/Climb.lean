import Blood.Compiler.Own.Flow.Handles

namespace Blood.Compiler.Own.Flow
open Overlap (Key)
open Raw (State)
open Intern (atId PathKey key base)

variable {d : Domains} {i : Id} {p : Raw.Path} {n : Nat}

/-- With budget at least the current ordinal the physical up links
visit enough ancestors to decide the strict prefix test. -/
theorem climb_exact (ok : Ready d.tree) (test : Test) (row : d.tree.paths[i.index]? = some p)
    (budget : i.index ≤ n) :
    ∃ yes, climb d test n p.up = some yes ∧ (yes = true ↔ Above d test p.addr) := by
  induction n generalizing i p with
  | zero =>
    have h := ok.ordered _ _ row
    unfold Raw.Linked at h
    cases parent : p.up with
    | none =>
      rw [parent] at h
      exact ⟨false, rfl, by simp [no_above (d := d) test h]⟩
    | some j =>
      rw [parent] at h
      have := h.1
      omega
  | succ n ih =>
    have h := ok.ordered _ _ row
    unfold Raw.Linked at h
    cases parent : p.up with
    | none =>
      rw [parent] at h
      exact ⟨false, rfl, by simp [no_above (d := d) test h]⟩
    | some j =>
      rw [parent] at h
      obtain ⟨prev, q, x, got, projected⟩ := h
      rw [projected, above_project ok test got]
      cases hdl : test.accept (d.handle j) with
      | true => exact ⟨true, by simp [climb, hdl], by simp⟩
      | false =>
        obtain ⟨yes, value, exactness⟩ := ih got (by omega)
        exact ⟨yes, by simp [climb, hdl, Domains.parent, got, value], by simpa⟩

theorem behind_exact (ok : Ready d.tree) (test : Test)
    (row : d.tree.paths[i.index]? = some p) :
    ∃ yes, behind d test i = some yes ∧ (yes = true ↔ Above d test p.addr) := by
  have bound := Nat.le_of_lt (List.getElem?_eq_some_iff.mp row).choose
  simpa [behind, Domains.parent, row] using climb_exact ok test row bound

/-- The dedicated view check can never be more permissive than
the check that also counts mutable and slice ancestors. -/
theorem view_implies_ref (ok : Ready d.tree) (row : d.tree.paths[i.index]? = some p)
    (view : behind d .view i = some true) : behind d .reference i = some true := by
  obtain ⟨a, ra, ha⟩ := behind_exact ok .view row
  obtain ⟨b, rb, hb⟩ := behind_exact ok .reference row
  obtain ⟨j, q, get, strict, yes⟩ := ha.mp (Option.some.inj (ra.symm.trans view))
  have kind := of_decide_eq_true (show decide (d.handle j = .view) = true from yes)
  rw [rb, hb.mpr ⟨j, q, get, strict, by rw [kind]; rfl⟩]

end Blood.Compiler.Own.Flow
