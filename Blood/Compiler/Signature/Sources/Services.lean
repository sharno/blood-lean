import Blood.Compiler.Signature.Compact.Length
import Blood.Compiler.Signature.Merge

namespace Blood.Compiler.Signature.Sources
open Overlap (Key)

/-- ScopedService slots are u16, with no sentinel values. -/
abbrev Service := Fin 65536

/-- Sort first, without any assumptions about duplicate counts. -/
def order (xs : List Service) := xs.mergeSort (fun a b => decide (a.val ≤ b.val))

/-- Collapse each maximal run of equal slots. The choice of representative
has no observable effect since equality is equality of slot numbers. -/
def dedup : List Service → List Service
  | [] => []
  | x :: xs => if xs.head? = some x then dedup xs else x :: dedup xs

/-- The input to the second phase is in ascending order. -/
theorem ordered (xs : List Service) :
    (order xs).Pairwise (fun a b => a.val ≤ b.val) := by
  have h := List.pairwise_mergeSort (le := fun a b : Service => decide (a.val ≤ b.val))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => Nat.le_total _ _) xs
  exact h.imp fun h => of_decide_eq_true h

@[simp] theorem mem_dedup {s : Service} {xs : List Service} :
    s ∈ dedup xs ↔ s ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    rw [dedup]
    split
    next h =>
      have origin : x ∈ xs := by
        cases xs with
        | nil => contradiction
        | cons y ys => simp at h; simp [h]
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ origin) id⟩
    next => simp [ih]

theorem dedup_le (xs : List Service) : (dedup xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [dedup]
    split <;> simp <;> omega

/-- Strict ordering rules out all duplicates, including nonadjacent ones. -/
def Increasing (xs : List Service) := xs.Pairwise fun a b => a.val < b.val

theorem dedup_increasing {xs : List Service} (sorted : xs.Pairwise (fun a b => a.val ≤ b.val)) :
    Increasing (dedup xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨least, tail⟩ := List.pairwise_cons.mp sorted
    rw [dedup]
    split
    · exact ih tail
    next diff =>
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih tail⟩
      intro y h
      have mem := mem_dedup.mp h
      cases xs with
      | nil => contradiction
      | cons z zs =>
        have xz := least z List.mem_cons_self
        have ne : z ≠ x := by simpa using diff
        have apart : x.val ≠ z.val := fun h => ne (Fin.ext h.symm)
        have lt : x.val < z.val := by omega
        rcases List.mem_cons.mp mem with rfl | inTail
        · exact lt
        · exact Nat.lt_of_lt_of_le lt ((List.pairwise_cons.mp tail).1 y inTail)

/-- Complete service processing. -/
def services (xs : List Service) := dedup (order xs)

@[simp] theorem mem_services {s : Service} {xs : List Service} :
    s ∈ services xs ↔ s ∈ xs := by simp [services, order]

theorem services_le (xs : List Service) : (services xs).length ≤ xs.length := by
  have h := dedup_le (order xs)
  simpa [order, services] using h

theorem Increasing.unique {xs ys : List Service} (a : Increasing xs) (b : Increasing ys)
    (mem : ∀ s, s ∈ xs ↔ s ∈ ys) : xs = ys := by
  have nodup : ∀ {zs}, Increasing zs → zs.Nodup := fun ok =>
    List.Pairwise.imp (fun h => by intro same; subst_vars; omega) ok
  have perm := (List.perm_ext_iff_of_nodup (nodup a) (nodup b)).mpr mem
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h g => by omega) a b perm

theorem service_order (xs : List Service) : Increasing (services xs) :=
  dedup_increasing (ordered _)

end Blood.Compiler.Signature.Sources
