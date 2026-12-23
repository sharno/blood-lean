import Blood.Prove.Blocks.Stable

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

namespace Order

/-- The actual methods, evaluated at two entries, determine the relation
used by a stable ascending sort. Failure to evaluate does not count as
a successful comparison. -/
def Precedes (a b : Ranked) : Prop :=
  unordered.eval (a, ()) = some false ∧ unordered.eval (b, ()) = some false ∧
    ∃ k, compareKeys.eval (a, b, ()) = some k ∧ k ≠ .gt

theorem precedes_iff (a b : Ranked) : Precedes a b ↔ a.rank ≤ b.rank := by
  simp only [Precedes, unordered_eq, compare_eq, true_and, Option.some.injEq]
  have key : compare a.rank b.rank ≠ .gt ↔ a.rank ≤ b.rank := by
    rw [ne_eq, Std.compare_eq_gt, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le]
    omega
  constructor
  · rintro ⟨_, rfl, ok⟩
    exact key.mp ok
  · exact fun ok => ⟨_, rfl, key.mpr ok⟩

/-- The dependency on the library is a behavioral specification with
the exact ordering methods, independent of the sorting algorithm. -/
def LibrarySort (sort : List Ranked → List Ranked) : Prop :=
  ∀ rows, Stable Precedes rows (sort rows)

theorem library_iff (sort : List Ranked → List Ranked) :
    LibrarySort sort ↔ CorrectSort sort := by
  have eq : Precedes = fun a b => a.rank ≤ b.rank :=
    funext fun a => funext fun b => propext (precedes_iff a b)
  rw [LibrarySort, eq]
  rfl

theorem byRank_library : LibrarySort byRank :=
  (library_iff _).mpr byRank_correct

/-- The complete sequence tied at each rank is identical, preserving
multiplicity and order even for repeated block identifiers. -/
theorem equal_ranks {rank : List UInt32} {xs ys : List Nat}
    (stable : Stable (InOrder rank) xs ys) (r : UInt32) :
    ys.filter (fun i => rank[i]? == some r) = xs.filter (fun i => rank[i]? == some r) := by
  let p := fun i : Nat => rank[i]? == some r
  have sorted : (xs.filter p).Pairwise (InOrder rank) := by
    suffices h : ∀ zs : List Nat, (∀ i ∈ zs, rank[i]? = some r) →
        zs.Pairwise (InOrder rank) from h _ fun _ member =>
      eq_of_beq (List.mem_filter.mp member).2
    intro zs
    induction zs with
    | nil => exact fun _ => .nil
    | cons a rest ih =>
      intro all
      obtain ⟨head, tail⟩ := List.forall_mem_cons.mp all
      exact .cons (fun b member => ⟨r, r, head, tail b member, UInt32.le_refl _⟩) (ih tail)
  have sub := (stable.keeps _ List.filter_sublist sorted).filter p
  rw [List.filter_filter, show (fun a => p a && p a) = p by funext; simp] at sub
  exact (sub.eq_of_length (stable.perm.filter p).length_eq.symm).symm

/-- The interface used at a call site. -/
theorem sort_rpo (ops : Ops) (library : LibrarySort ops.sort) {xs : List Nat}
    {rank : List UInt32} (ok : Covered rank xs) :
    ∃ ys, program.run ops 0 (xs, rank, ()) = some (ys, xs, rank, ()) ∧
      Stable (InOrder rank) xs ys ∧
      ∀ r, ys.filter (fun i => rank[i]? == some r) = xs.filter (fun i => rank[i]? == some r) := by
  obtain ⟨ys, result, stable⟩ := sound ops ((library_iff _).mp library) ok 0
  exact ⟨ys, result, stable, equal_ranks stable⟩

end Order

end Blood.Prove.Blocks
