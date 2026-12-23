import Blood.Compiler.Signature.Subsumes

namespace Blood.Compiler.Signature
open Overlap (Key)
open Std

/-- Strictly sorted and pairwise incomparable for the selected mode. -/
def Canonical (m : Mode) (ps : List ParamPath) :=
  ps.Pairwise fun a b => Before a b ∧ ¬ Subsumes m a b

variable {m : Mode} {ps qs : List ParamPath} {x y z : ParamPath}

theorem Canonical.sorted (ok : Canonical m ps) : ps.Pairwise Le :=
  ok.imp fun h => h.1.le

theorem Canonical.nodup (ok : Canonical m ps) : ps.Nodup :=
  ok.imp fun h => h.1.ne

theorem Canonical.separate (ok : Canonical m ps) (left : x ∈ ps) (right : y ∈ ps)
    (sub : Subsumes m x y) : x = y := by
  induction ps with
  | nil => contradiction
  | cons p tail ih =>
    obtain ⟨head, rest⟩ := List.pairwise_cons.mp ok
    rcases List.mem_cons.mp left with rfl | hx
    · rcases List.mem_cons.mp right with rfl | hy
      · rfl
      · exact False.elim ((head _ hy).2 sub)
    · rcases List.mem_cons.mp right with rfl | hy
      · exact False.elim ((head _ hx).1.not_le sub.le)
      · exact ih rest hx hy

/-- Two canonical lists with identical semantics have the same
members, including all prefix relationships across handle steps. -/
theorem Canonical.ext_mem (ok : Canonical m ps) (valid : Canonical m qs)
    (eq : ∀ p, Includes m ps p ↔ Includes m qs p) (x : ParamPath) :
    x ∈ ps ↔ x ∈ qs := by
  have transfer {ps qs : List ParamPath} (can : Canonical m ps)
      (same : ∀ p, Includes m ps p ↔ Includes m qs p) (mem : x ∈ ps) : x ∈ qs := by
    obtain ⟨y, yin, yx⟩ := (same x).mp ⟨x, mem, .refl _ _⟩
    obtain ⟨z, zin, zy⟩ := (same y).mpr ⟨y, yin, .refl _ _⟩
    have zx := can.separate zin mem (zy.trans yx)
    subst z
    exact (yx.antisymm zy) ▸ yin
  exact ⟨transfer ok eq, transfer valid fun p => (eq p).symm⟩

private theorem same_order (ordered : ps.Pairwise Le) (other : qs.Pairwise Le)
    (perm : ps.Perm qs) : ps = qs := by
  induction ps generalizing qs with
  | nil => exact List.Perm.nil_eq perm
  | cons p ps ih =>
    cases qs with
    | nil => exact List.Perm.nil_eq perm.symm |>.symm
    | cons q qs =>
      have min {p : ParamPath} {ps : List ParamPath} (s : (p :: ps).Pairwise Le)
          {q : ParamPath} (mem : q ∈ p :: ps) : Le p q := by
        rcases List.mem_cons.mp mem with rfl | h
        · exact .refl _
        · exact (List.pairwise_cons.mp s).1 _ h
      have eq := (min ordered (perm.symm.mem_iff.mp List.mem_cons_self)).antisymm
        (min other (perm.mem_iff.mp List.mem_cons_self))
      subst q
      exact congrArg (p :: ·) (ih (List.pairwise_cons.mp ordered).2
        (List.pairwise_cons.mp other).2 (List.Perm.cons_inv perm))

/-- Sorting and deduplication have a unique answer independent of the
sort algorithm, input order and the number of duplicates. -/
theorem Canonical.unique (ok : Canonical m ps) (valid : Canonical m qs)
    (eq : ∀ p, Includes m ps p ↔ Includes m qs p) : ps = qs :=
  same_order ok.sorted valid.sorted
    ((List.perm_ext_iff_of_nodup ok.nodup valid.nodup).mpr (ok.ext_mem valid eq))

/-- Independent contract for the vector sort. -/
structure Sorted (before after : List ParamPath) : Prop where
  /-- No inserted or lost entries. -/
  perm : after.Perm before
  /-- The comparator is the declared argument/steps order. -/
  order : after.Pairwise Le

theorem Sorted.unique {a b c : List ParamPath} (ab : Sorted a b) (ac : Sorted a c) : b = c :=
  same_order ab.order ac.order (ab.perm.trans ac.perm.symm)

/-- A structurally recursive comparison sort for reduction inside the
kernel. The proof and replay can use any implementation of Sorted. -/
def insert (x : ParamPath) : List ParamPath → List ParamPath
  | [] => [x]
  | y :: ys => if Le x y then x :: y :: ys else y :: insert x ys

theorem inserted (x : ParamPath) (ordered : ps.Pairwise Le) :
    Sorted (x :: ps) (insert x ps) := by
  induction ps with
  | nil => exact ⟨.refl _, List.pairwise_singleton _ _⟩
  | cons y ys ih =>
    obtain ⟨all, rest⟩ := List.pairwise_cons.mp ordered
    rw [insert]
    split
    next le =>
      refine ⟨.refl _, .cons ?_ ordered⟩
      intro p mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact le
      · exact le.trans (all p old)
    next gt =>
      obtain ⟨perm, order⟩ := ih rest
      refine ⟨(perm.cons y).trans (.swap x y ys), .cons ?_ order⟩
      intro p mem
      rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | old
      · exact (Before.of_not_le gt).le
      · exact all p old

/-- Executable order for small fixtures. -/
def sort (ps : List ParamPath) := ps.foldr insert []

theorem sorted (ps : List ParamPath) : Sorted ps (sort ps) := by
  induction ps with
  | nil => exact ⟨.nil, .nil⟩
  | cons x xs ih =>
    have h := inserted x ih.order
    exact ⟨h.perm.trans (ih.perm.cons _), h.order⟩

theorem merge_equivalent (ps : List ParamPath) :
    sort ps = ps.mergeSort fun a b => decide (Le a b) := by
  apply (sorted ps).unique
  refine ⟨List.mergeSort_perm _ _, ?_⟩
  have h := List.pairwise_mergeSort (le := fun a b => decide (Le a b))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Le.trans)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Le.total) ps
  exact h.imp fun h => of_decide_eq_true h

end Blood.Compiler.Signature
