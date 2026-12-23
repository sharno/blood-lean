import Blood.Compiler.Own.Flow.Address

namespace Blood.Compiler.Own.Flow
open Overlap (Key)
open Raw (State)
open Intern (atId PathKey key base)

/-- The slot collector stores at most one Element along a path.
All other projections keep their relative order. -/
def collapse (seen : Bool) : List Key → List Key
  | [] => []
  | x :: xs =>
    if x == Step.element && seen then collapse seen xs
    else x :: collapse (seen || x == Step.element) xs

/-- Longest successful edge-map lookup. A miss ends the walk at
the current path instead of skipping the missing component. -/
def deepest (s : State) (i : Id) : List Key → Id
  | [] => i
  | x :: xs =>
    match s.children ⟨i, x⟩ with
    | none => i
    | some j => deepest s j xs

/-- The returned prefix contains every other reachable prefix.
The comparison is on steps rather than numerical path ids. -/
structure Longest (s : State) (i : Id) (xs : List Key) (j : Id) (ys : List Key) : Prop where
  /-- Only requested edges are followed. -/
  pre : ys <+: xs
  /-- All edges of the prefix are present. -/
  found : follow s i ys = some j
  /-- No additional requested edge can be taken. -/
  maximal : ∀ zs k, zs <+: xs → follow s i zs = some k → zs <+: ys

theorem longest (s : State) (i : Id) (xs : List Key) :
    ∃ ys, Longest s i xs (deepest s i xs) ys := by
  induction xs generalizing i with
  | nil => exact ⟨[], List.prefix_refl _, rfl, fun _ _ h _ => h⟩
  | cons x xs ih =>
    rw [deepest]
    cases edge : s.children ⟨i, x⟩ with
    | none =>
      refine ⟨[], List.nil_prefix, rfl, ?_⟩
      intro zs k pre hit
      cases zs with
      | nil => exact List.nil_prefix
      | cons z zs =>
        obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp pre
        rw [follow, List.foldlM_cons, edge] at hit
        contradiction
    | some j =>
      obtain ⟨ys, sub, ran, max⟩ := ih j
      refine ⟨x :: ys, List.cons_prefix_cons.mpr ⟨rfl, sub⟩, ?_, ?_⟩
      · rw [follow, List.foldlM_cons, edge]
        exact ran
      · intro zs k pre hit
        cases zs with
        | nil => exact List.nil_prefix
        | cons z zs =>
          obtain ⟨rfl, within⟩ := List.cons_prefix_cons.mp pre
          rw [follow, List.foldlM_cons, edge] at hit
          exact List.cons_prefix_cons.mpr ⟨rfl, max zs k within hit⟩

theorem Longest.unique {s : State} {i j k : Id} {xs ys zs : List Key}
    (a : Longest s i xs j ys) (b : Longest s i xs k zs) : ys = zs ∧ j = k := by
  have yz := b.maximal ys j a.pre a.found
  have zy := a.maximal zs k b.pre b.found
  have eq := yz.eq_of_length_le zy.length_le
  subst zs
  exact ⟨rfl, Option.some.inj (a.found.symm.trans b.found)⟩

theorem collapse_append (seen : Bool) (xs ys : List Key) :
    collapse seen (xs ++ ys) =
      collapse seen xs ++ collapse (seen || xs.contains Step.element) ys := by
  induction xs generalizing seen with
  | nil => simp [collapse]
  | cons x xs ih =>
    by_cases elem : x = Step.element
    · subst x
      cases seen <;> simp [collapse, ih]
    · simp [collapse, beq_eq_false_iff_ne.mpr elem, Ne.symm elem, ih]

theorem collapse_after_element (xs : List Key) :
    collapse true xs = xs.filter (fun x => x != Step.element) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases e : x = Step.element <;> simp [collapse, e, ih]

theorem collapse_fixed (seen : Bool) (xs : List Key) :
    collapse seen (collapse seen xs) = collapse seen xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x = Step.element <;> cases seen <;> simp [collapse, e, ih]

end Blood.Compiler.Own.Flow
