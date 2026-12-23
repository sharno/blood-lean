/-! Finite exploration for independent path witnesses. Saturation has a
cardinality bound, so a checker need not guess how many times to unroll a loop. -/
namespace Blood.Compiler.Dataflow

/-- Directed transitions and one initial state. -/
structure Search (σ : Type) where
  /-- Starting point. -/
  start : σ
  /-- All one-step successors. -/
  next : σ → List σ

namespace Search

variable {σ : Type} (f : Search σ)

/-- The path semantics has no fuel parameter. -/
inductive Reaches : σ → Prop where
  /-- Empty path. -/
  | start : Reaches f.start
  /-- Extend a finite path. -/
  | edge {x y} (prior : Reaches x) (step : y ∈ f.next x) : Reaches y

variable [DecidableEq σ]

/-- Insert new nodes while preserving every existing one. -/
def extend (seen more : List σ) : List σ := more.foldr List.insert seen

/-- Raise the path-length bound by one. -/
def expand (seen : List σ) : List σ := extend seen (seen.flatMap f.next)

/-- After n rounds all reachable states at distance at most n are present. -/
def explore : Nat → List σ
  | 0 => [f.start]
  | n + 1 => f.expand (explore n)

variable {f} {x y : σ} {xs ys : List σ} {n : Nat}

theorem mem_extend : x ∈ extend xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction ys with
  | nil => simp [extend]
  | cons a rest ih =>
    change x ∈ List.insert a (extend xs rest) ↔ _
    rw [List.mem_insert_iff, ih, List.mem_cons]
    grind

theorem nodup_extend (h : xs.Nodup) : (extend xs ys).Nodup := by
  induction ys with
  | nil => exact h
  | cons a rest ih =>
    change (List.insert a (extend xs rest)).Nodup
    unfold List.insert
    split
    · exact ih
    · rename_i miss
      exact List.nodup_cons.mpr ⟨by simpa using miss, ih⟩

theorem mem_expand : y ∈ f.expand xs ↔ y ∈ xs ∨ ∃ a ∈ xs, y ∈ f.next a := by
  rw [expand, mem_extend, List.mem_flatMap]

theorem nodup (f : Search σ) (n : Nat) : (f.explore n).Nodup := by
  induction n with
  | zero => simp [explore]
  | succ n ih => exact nodup_extend ih

theorem included : f.explore n ⊆ f.explore (n + 1) :=
  fun _ h => mem_expand.mpr (.inl h)

theorem initial : f.start ∈ f.explore n := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih => exact included ih

theorem reached (seen : x ∈ f.explore n) : f.Reaches x := by
  induction n generalizing x with
  | zero =>
    obtain rfl := List.mem_singleton.mp seen
    exact .start
  | succ n ih =>
    rcases mem_expand.mp seen with prior | ⟨a, found, edge⟩
    · exact ih prior
    · exact .edge (ih found) edge

/-- At every stage either the search is complete or each round so far
added at least one state. An arbitrary successor order is allowed. -/
theorem progress (f : Search σ) (n : Nat) :
    (∀ a, f.Reaches a → a ∈ f.explore n) ∨ n + 1 ≤ (f.explore n).length := by
  induction n with
  | zero => exact .inr (Nat.le_refl _)
  | succ n ih =>
    rcases ih with done | many
    · exact .inl fun a path => included (done a path)
    by_cases closed : ∀ a ∈ f.explore n, ∀ b ∈ f.next a, b ∈ f.explore n
    · left
      intro a path
      apply included
      induction path with
      | start => exact initial
      | edge prior step ih => exact closed _ ih _ step
    · simp at closed
      obtain ⟨a, ha, b, edge, miss⟩ := closed
      have all : b :: f.explore n ⊆ f.explore (n + 1) := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | old
        · exact mem_expand.mpr (.inr ⟨a, ha, edge⟩)
        · exact included old
      have bigger := (List.nodup_cons.mpr ⟨miss, nodup f n⟩).length_le_of_subset all
      exact .inr (Nat.le_trans (Nat.succ_le_succ many) bigger)

/-- A finite domain bounds the search. The domain itself may contain
unreachable states or even duplicates. -/
theorem exact {domain : List σ} (bound : ∀ a, f.Reaches a → a ∈ domain) :
    x ∈ f.explore domain.length ↔ f.Reaches x := by
  refine ⟨reached, ?_⟩
  rcases f.progress domain.length with done | many
  · exact done x
  · have small := (f.nodup domain.length).length_le_of_subset
      (show f.explore domain.length ⊆ domain from fun a h => bound a (reached h))
    omega

end Search
end Blood.Compiler.Dataflow
