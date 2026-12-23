import Blood.Compiler.Types.Walk

/-! A repeated pair may be skipped before even one of its descendants has
finished. The inductive hypothesis is agreement through a finite depth,
so recording the current pair cannot justify a circular success. -/
namespace Blood.Compiler.Types.Walk
open Arena

variable {δ : Type} {a : Arena δ} {n m x y : Nat} {seen kids : List Pair}

/-- All projections strictly shorter than this bound yield equal observations. -/
def Agree (a : Arena δ) (n x y : Nat) : Prop :=
  ∀ path : List Nat, path.length < n → a.observe x path = a.observe y path

private theorem shorter (h : Every (Agree a n) seen) (le : m ≤ n) : Every (Agree a m) seen :=
  fun u v mem path lt => h u v mem path (Nat.lt_of_lt_of_le lt le)

private theorem swap (h : Agree a n x y) : Agree a n y x :=
  fun path lt => (h path lt).symm

private theorem mark (h : Every (Agree a n) seen) (p : Agree a n x y) (warm : Nat) :
    Every (Agree a n) (record warm seen x y) := by
  unfold record
  split
  · rw [key, every_cons]
    constructor
    · cases Nat.le_total x y with
      | inl le => simpa [Nat.min_eq_left le, Nat.max_eq_right le] using p
      | inr le => simpa [Nat.min_eq_right le, Nat.max_eq_left le] using swap p
    · exact h
  · exact h

private theorem skip (h : Every (Agree a n) seen) (early : x = y ∨ key x y ∈ seen) :
    Agree a n x y := by
  rcases early with rfl | mem
  · exact fun _ _ => rfl
  · have p := h _ _ mem
    cases Nat.le_total x y with
    | inl le => simpa [Nat.min_eq_left le, Nat.max_eq_right le] using p
    | inr le => simpa [Nat.min_eq_right le, Nat.max_eq_left le] using swap p

variable [DecidableEq δ] {order : Order} {warm fuel : Nat} {ps : List Pair}

private theorem deeper (matchHead : expand a.name a.nodes x a.name a.nodes y = some kids)
    (h : Every (Agree a n) kids) : Agree a (n + 1) x y := by
  obtain ⟨p, q, pa, qb, heads, len, rfl⟩ := expansion matchHead
  have m : a.Matches a (Agree a n) x y := ⟨p, q, pa, qb, heads, len, h⟩
  intro xs lt
  cases xs with
  | nil => simp [Arena.observe, pa, qb, heads, len]
  | cons i path => exact m.next (path := path) (fun _ _ agree => agree path (Nat.lt_of_succ_lt_succ lt)) i

/-- Acceptance guarantees agreement to every depth for which the already
seen pairs agree. No shape or finiteness hypothesis on the unfolding. -/
theorem sound_depth (ok : run a order fuel warm seen ps = some true) (d : Nat)
    (known : Every (Agree a d) seen) : Every (Agree a d) ps := by
  induction fuel generalizing d warm seen ps with
  | zero =>
    cases ps with
    | nil => simp [Every]
    | cons => rw [run.eq_2] at ok; contradiction
  | succ fuel ih =>
    cases ps with
    | nil => simp [Every]
    | cons pair rest =>
      obtain ⟨u, v⟩ := pair
      rw [run.eq_3] at ok
      rw [every_cons]
      split at ok
      next early => exact ⟨skip known early, ih ok d known⟩
      next =>
        split at ok
        · contradiction
        next children head =>
          have self : ∀ k ≤ d, Agree a k u v := by
            intro k
            induction k with
            | zero => exact fun _ _ lt => False.elim (Nat.not_lt_zero _ lt)
            | succ k smaller =>
              intro le
              have bound : k ≤ d := Nat.le_of_succ_le le
              have recorded := mark (shorter known bound) (smaller bound) warm
              exact deeper head (every_add.mp (ih ok k recorded)).2
          have now := self d (Nat.le_refl _)
          exact ⟨now, (every_add.mp (ih ok d (mark known now warm))).1⟩

/-- Even an externally supplied budget too small to finish a different
input cannot induce a false success. -/
theorem sound (ok : run a order fuel warm [] [(x, y)] = some true) : a.Same x a y := by
  intro path
  exact (every_cons.mp (sound_depth ok (path.length + 1) (by simp [Every]))).1 path
    (Nat.lt_succ_self _)

end Blood.Compiler.Types.Walk
