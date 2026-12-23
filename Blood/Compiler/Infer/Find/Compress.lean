import Blood.Compiler.Infer.Find.Redirect

namespace Blood.Compiler.Infer.Program
open Prove.Source.Typed.Control (Stmt Exit repeatWhile resume)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

/-- Execute exactly the traversal supplied to the ordinary loop interpreter. -/
abbrev descend (fuel : Nat) :=
  repeatWhile (fun _ => some true) (pathBody.run localRuntime fuel)

/-- The model's post-state after compression. -/
def compressed (w : Walk) (t : Table) (v : Var) (n : Nat) : Table :=
  { t with rows.slots := compress w.root n v t.rows.slots }

variable {w : Walk} {v : Var} {t : Table}

theorem stop_descend (fuel budget n : Nat)
    (stop : v = w.root ∨ v.index ≥ t.rows.slots.length ∨ n = 0) :
    descend fuel (budget+1) (w.args t v n) = some (.normal, w.args t v n) := by
  rw [descend, repeatWhile]
  simp only [Option.bind_eq_bind, Option.bind_some, ite_true, path_stop _ _ stop]
  rfl

theorem compress_step (n : Nat) {p : Var} (ne : v ≠ w.root)
    (hit : t.rows.slots[v.index]? = some (.link p)) :
    compressed w t v (n+1) = compressed w (shorter t w.root v p) p n := by
  by_cases same : p = w.root <;> simp [compressed, compress, ne, hit, shorter, same]

/-- Compression uses the initial row count even after a write. Each
update keeps the ranks, journal and all non-slot fields unchanged. -/
theorem path_exact (fuel : Nat) (w : Walk) (t : Table) (v : Var) (n budget : Nat)
    (enough : n < budget) :
    ∃ last left, descend fuel budget (w.args t v n) =
      some (.normal, w.args (compressed w t v n) last left) := by
  induction n generalizing t v budget with
  | zero =>
    cases budget with
    | zero => omega
    | succ budget => exact ⟨v, 0, stop_descend fuel budget _ (.inr (.inr rfl))⟩
  | succ n ih =>
    cases budget with
    | zero => omega
    | succ budget =>
      by_cases reaches : v = w.root
      · have eq : compressed w t v (n+1) = t := by simp [compressed, compress, reaches]
        rw [eq]
        exact ⟨v, n+1, stop_descend fuel budget _ (.inl reaches)⟩
      cases hit : t.rows.slots[v.index]? with
      | none =>
        have eq : compressed w t v (n+1) = t := by simp [compressed, compress, reaches, hit]
        rw [eq]
        exact ⟨v, n+1, stop_descend fuel budget _ (.inr (.inl (List.getElem?_eq_none_iff.mp hit)))⟩
      | some s =>
        rw [descend, repeatWhile]
        simp only [Option.bind_eq_bind, Option.bind_some, ite_true, path_step _ _ reaches hit]
        cases s with
        | link p =>
          rw [compress_step n reaches hit]
          exact ih _ p budget (by omega)
        | unbound | bound =>
          have eq : compressed w t v (n+1) = t := by simp [compressed, compress, reaches, hit]
          rw [eq]
          exact ⟨v, n, rfl⟩

end Blood.Compiler.Infer.Program
