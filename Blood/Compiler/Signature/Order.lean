import Blood.Compiler.Overlap.Specification

namespace Blood.Compiler.Signature
open Overlap (Key)
open Std

attribute [local instance] lexOrd

/-- Constructor order and declaration-order payloads of the derived
PathStep comparator. The variant ordinal precedes its field number. -/
def code : Key → Nat × Nat × Nat
  | .field i => (0, i, 0)
  | .payload v i => (1, v, i)
  | .index () => (2, 0, 0)
  | .deref => (3, 0, 0)
  | .unionField i => (4, i, 0)

theorem code_injective {a b : Key} (h : code a = code b) : a = b := by
  cases a <;> cases b <;> simp_all [code]

scoped instance : Ord (Step Unit) := ⟨compareOn code⟩

scoped instance : TransOrd (Step Unit) := inferInstanceAs (TransCmp (compareOn code))

scoped instance : LawfulEqOrd (Step Unit) where
  eq_of_compare h := code_injective (LawfulEqOrd.eq_of_compare h)

/-- A signature path sorts first by formal argument and then
lexicographically by steps. -/
def pathKey (p : ParamPath) := (p.input, p.steps)

scoped instance : Ord ParamPath := ⟨compareOn pathKey⟩

scoped instance : TransOrd ParamPath := inferInstanceAs (TransCmp (compareOn pathKey))

scoped instance : LawfulEqOrd ParamPath where
  eq_of_compare {a b} h := by
    have eq : pathKey a = pathKey b := LawfulEqOrd.eq_of_compare h
    cases a; cases b
    simp_all [pathKey]

theorem path_order (a b : ParamPath) :
    compare a b = (compare a.input b.input).then (compare a.steps b.steps) := rfl

/-- Strict order used by both binary searches. -/
def Before (a b : ParamPath) : Prop := compare a b = .lt

/-- Non-strict companion used for sorting. -/
def Le (a b : ParamPath) : Prop := (compare a b).isLE = true

instance (a b : ParamPath) : Decidable (Before a b) := inferInstanceAs (Decidable (_ = Ordering.lt))

instance (a b : ParamPath) : Decidable (Le a b) := inferInstanceAs (Decidable (_ = true))

variable {a b c : ParamPath}

theorem Le.refl (a : ParamPath) : Le a a := by simp [Le]

theorem Le.trans (ab : Le a b) (bc : Le b c) : Le a c := TransOrd.isLE_trans ab bc

theorem Before.le (ab : Before a b) : Le a b := by unfold Before at ab; simp [Le, ab]

theorem Before.trans (ab : Before a b) (bc : Before b c) : Before a c :=
  TransCmp.lt_trans ab bc

theorem Before.trans_le (ab : Before a b) (bc : Le b c) : Before a c :=
  TransCmp.lt_of_lt_of_isLE ab bc

theorem Le.trans_before (ab : Le a b) (bc : Before b c) : Before a c :=
  TransCmp.lt_of_isLE_of_lt ab bc

theorem Before.irrefl (a : ParamPath) : ¬ Before a a := by simp [Before]

theorem Before.ne (ab : Before a b) : a ≠ b := by
  rintro rfl
  exact irrefl a ab

theorem Before.asymm (ab : Before a b) : ¬ Before b a := OrientedCmp.not_lt_of_lt ab

theorem Before.not_le (ab : Before a b) : ¬ Le b a := OrientedCmp.not_isLE_of_lt ab

theorem Le.not_before (ab : Le a b) : ¬ Before b a := OrientedCmp.not_lt_of_isLE ab

theorem Le.antisymm (ab : Le a b) (ba : Le b a) : a = b :=
  LawfulEqOrd.eq_of_compare (OrientedCmp.isLE_antisymm ab ba)

theorem Le.or_eq (ab : Le a b) : Before a b ∨ a = b := by
  unfold Before
  rw [← LawfulEqOrd.compare_eq_iff_eq (a := a) (b := b)]
  unfold Le at ab
  cases h : compare a b <;> simp_all

theorem Le.of_not_before (ab : ¬ Before b a) : Le a b := by
  unfold Before at ab
  unfold Le
  rw [OrientedOrd.eq_swap]
  cases h : compare b a <;> simp_all

theorem Before.of_not_le (ab : ¬ Le b a) : Before a b := OrientedCmp.lt_of_not_isLE ab

theorem Le.total (a b : ParamPath) : Le a b ∨ Le b a := by
  by_cases h : Before a b
  · exact .inl h.le
  · exact .inr (.of_not_before h)

/-- Operationally visible prefix, including formal argument equality. -/
structure Covers (a b : ParamPath) : Prop where
  /-- The two paths name the same parameter. -/
  same : a.input = b.input
  /-- The candidate's steps occur at the start of the other path. -/
  prefixOf : a.steps <+: b.steps

instance (a b : ParamPath) : Decidable (Covers a b) :=
  decidable_of_iff (a.input = b.input ∧ a.steps <+: b.steps)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.same, h.prefixOf⟩⟩

theorem Covers.refl (a : ParamPath) : Covers a a := ⟨rfl, List.prefix_refl _⟩

theorem Covers.trans (ab : Covers a b) (bc : Covers b c) : Covers a c :=
  ⟨ab.same.trans bc.same, ab.prefixOf.trans bc.prefixOf⟩

private theorem steps_le {xs ys : List Key} (pre : xs <+: ys) :
    (compare xs ys).isLE = true := by
  obtain ⟨tail, rfl⟩ := pre
  induction xs with
  | nil => cases tail <;> rfl
  | cons x xs ih => simp [List.compare_cons_cons, ih]

theorem Covers.le (ab : Covers a b) : Le a b := by
  simp [Le, path_order, ab.same, steps_le ab.prefixOf]

theorem Covers.antisymm (ab : Covers a b) (ba : Covers b a) : a = b :=
  ab.le.antisymm ba.le

/-- Any two prefixes of a fixed key are comparable. -/
theorem Covers.chain (ac : Covers a c) (bc : Covers b c) (ab : Le a b) : Covers a b := by
  have same := ac.same.trans bc.same.symm
  rcases List.prefix_or_prefix_of_prefix ac.prefixOf bc.prefixOf with p | q
  · exact ⟨same, p⟩
  · have eq := ab.antisymm (Covers.le ⟨same.symm, q⟩)
    rw [eq]
    exact .refl _

private theorem extend_left {xs ys : List Key} (lt : compare xs ys = .lt)
    (apart : ¬ xs <+: ys) (zs : List Key) : compare (xs ++ zs) ys = .lt := by
  induction xs generalizing ys with
  | nil => exact False.elim (apart List.nil_prefix)
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [List.compare_cons_cons] at lt
      rw [List.cons_append, List.compare_cons_cons]
      cases order : compare x y with
      | lt => rfl
      | gt => rw [order] at lt; contradiction
      | eq =>
        rw [order] at lt
        obtain rfl := LawfulEqOrd.eq_of_compare order
        exact ih lt (fun h => apart (List.cons_prefix_cons.mpr ⟨rfl, h⟩))

/-- Extending one side of an existing divergence never changes the order. -/
theorem Before.extend (ab : Before a b) (apart : ¬ Covers a b) (ac : Covers a c) : Before c b := by
  rw [Before, path_order] at ab ⊢
  rw [← ac.same]
  cases order : compare a.input b.input with
  | lt => rfl
  | gt => rw [order] at ab; contradiction
  | eq =>
    rw [order] at ab
    obtain ⟨tail, eq⟩ := ac.prefixOf
    rw [← eq]
    exact extend_left ab (fun h => apart ⟨LawfulEqOrd.eq_of_compare order, h⟩) _

/-- All extensions of one argument path occupy a contiguous region in
the sorted order. -/
theorem Covers.between (ac : Covers a c) (ab : Le a b) (bc : Le b c) : Covers a b := by
  rcases ab.or_eq with first | rfl
  · by_cases hit : Covers a b
    · exact hit
    · exact False.elim (bc.not_before (first.extend hit ac))
  · exact .refl _

end Blood.Compiler.Signature
