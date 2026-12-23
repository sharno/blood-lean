import Blood.Compiler.Signature.Search.Binary

namespace Blood.Compiler.Signature.Search
open Overlap (Key)

/-- The matched length before either vector ends or its next steps differ. -/
def lcp : List Key → List Key → Nat
  | [], _ | _ :: _, [] => 0
  | x :: xs, y :: ys => if x = y then lcp xs ys + 1 else 0

/-- A certificate of the exact longest common prefix length. -/
structure Common (xs ys : List Key) (n : Nat) : Prop where
  /-- The reported position is attainable on the left. -/
  left : n ≤ xs.length
  /-- The reported position is attainable on the right. -/
  right : n ≤ ys.length
  /-- Matched steps are equal. -/
  same : xs.take n = ys.take n
  /-- Every other common prefix is shorter or equal. -/
  longest : ∀ {zs}, zs <+: xs → zs <+: ys → zs.length ≤ n

theorem common (xs ys : List Key) : Common xs ys (lcp xs ys) := by
  induction xs generalizing ys with
  | nil => exact ⟨Nat.le_refl _, Nat.zero_le _, rfl, fun h _ => h.length_le⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨Nat.zero_le _, Nat.le_refl _, rfl, fun _ h => h.length_le⟩
    | cons y ys =>
      rw [lcp]
      split
      next eq =>
        subst y
        obtain ⟨l, r, same, longest⟩ := ih ys
        refine ⟨Nat.succ_le_succ l, Nat.succ_le_succ r, by simp [same], ?_⟩
        intro zs a b
        cases zs with
        | nil => exact Nat.zero_le _
        | cons z zs =>
          exact Nat.succ_le_succ (longest (List.cons_prefix_cons.mp a).2
            (List.cons_prefix_cons.mp b).2)
      next ne =>
        refine ⟨Nat.zero_le _, Nat.zero_le _, rfl, ?_⟩
        intro zs a b
        cases zs with
        | nil => exact Nat.le_refl _
        | cons z zs => exact False.elim (ne ((List.cons_prefix_cons.mp a).1.symm.trans
            (List.cons_prefix_cons.mp b).1))

/-- A temporary query key. The source compares this prefix without
building a fresh vector. -/
def key (p : ParamPath) (k : Nat) : ParamPath := ⟨p.input, p.steps.take k⟩

variable {p q prev : ParamPath} {k j : Nat}

theorem key_size (le : k ≤ p.steps.length) : (key p k).steps.length = k := by
  simp [key, Nat.min_eq_left le]

theorem key_full (p : ParamPath) : key p p.steps.length = p := by simp [key]

theorem key_covers (p : ParamPath) (k : Nat) : Covers (key p k) p := ⟨rfl, List.take_prefix _ _⟩

theorem key_chain (p : ParamPath) (le : j ≤ k) : Covers (key p j) (key p k) :=
  ⟨rfl, List.prefix_take_iff.mpr ⟨List.take_prefix _ _, Nat.le_trans (List.length_take_le _ _) le⟩⟩

theorem key_sub (low : floor p.steps ≤ k) (high : k ≤ p.steps.length) :
    Subsumes .through (key p k) p := ⟨key_covers _ _, by rw [key_size high]; exact low⟩

theorem key_cutoff (low : floor p.steps ≤ k) (high : k ≤ p.steps.length) :
    floor (key p k).steps = floor p.steps := (key_sub low high).same_cutoff

/-- A shorter common key of a predecessor and the search key. -/
def shared (prev p : ParamPath) (k : Nat) : Nat := lcp prev.steps (key p k).steps

theorem shared_le (prev : ParamPath) (high : k ≤ p.steps.length) : shared prev p k ≤ k := by
  have bound := (common prev.steps (key p k).steps).right
  rw [key_size high] at bound
  exact bound

/-- The common key is an ancestor of the predecessor. -/
theorem precedes (same : prev.input = p.input) (high : k ≤ p.steps.length) :
    Covers (key p (shared prev p k)) prev := by
  have info := common prev.steps (key p k).steps
  have bound := info.right
  rw [key_size high] at bound
  refine ⟨same.symm, ?_⟩
  have eq := info.same
  change _ = List.take _ (List.take k p.steps) at eq
  rw [List.take_take, Nat.min_eq_left bound] at eq
  rw [key, shared]
  simp only [← eq, List.take_prefix]

theorem shorter (lt : Before prev (key p k)) (same : prev.input = p.input)
    (high : k ≤ p.steps.length) : shared prev p k < k := by
  have bound : shared prev p k ≤ k := shared_le prev high
  rcases Nat.eq_or_lt_of_le bound with eq | small
  · have cover := precedes same high
    rw [eq] at cover
    exact False.elim (lt.not_le cover.le)
  · exact small

/-- A full-length matched prefix is exactly the predecessor. -/
theorem equal_prev (same : prev.input = p.input) (high : k ≤ p.steps.length)
    (eq : prev.steps.length = shared prev p k) :
    key p (shared prev p k) = prev := by
  have cover := precedes same high
  have bound : shared prev p k ≤ p.steps.length :=
    Nat.le_trans (shared_le prev high) high
  have steps := cover.prefixOf.eq_of_length_le (by simp [key_size bound, eq])
  exact cover.antisymm ⟨cover.same.symm, by rw [steps]; exact List.prefix_refl _⟩

end Blood.Compiler.Signature.Search
