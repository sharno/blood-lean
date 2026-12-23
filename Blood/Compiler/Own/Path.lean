import Blood.Compiler.Overlap.Specification

/-! The part of an ownership path used by the constant-time ancestry
test and the fallback to the shared alias classifier. Identifiers are
table ordinals. Times are natural numbers until the width check in the
traversal. A path is always the actual stored root, including its arena
block when one is present. -/
namespace Blood.Compiler.Own
open Overlap (Key aliases)

/-- A coordinate into the ownership path table. -/
structure Id where
  /-- Zero-based dense index. -/
  index : Nat
deriving DecidableEq, Repr

/-- A path in the shared vocabulary, after erasing index temporaries. -/
structure Address where
  /-- Storage object. -/
  root : Root
  /-- Projections starting at that object. -/
  steps : List Key
deriving DecidableEq

/-- The graph spelling of a place projected into the ownership table. -/
def address (p : Place) : Address := ⟨p.root, p.steps.map Step.eraseIndex⟩

/-- Root-sensitive prefix, independent of traversal order. -/
def Address.Covers (a b : Address) : Prop := a.root = b.root ∧ a.steps <+: b.steps

instance (a b : Address) : Decidable (a.Covers b) := by
  unfold Address.Covers
  infer_instance

/-- Strict ancestry, for children and deeper descendants. -/
def Address.Above (a b : Address) : Prop := a.Covers b ∧ ¬b.Covers a

/-- Two incomparable paths can still be aliases, for example when
different union fields begin at the same address. -/
def Address.Incomparable (a b : Address) : Prop := ¬a.Covers b ∧ ¬b.Covers a

instance (a b : Address) : Decidable (a.Above b) := by unfold Address.Above; infer_instance
instance (a b : Address) : Decidable (a.Incomparable b) := by
  unfold Address.Incomparable
  infer_instance

namespace Address

variable {a b c : Address}

theorem Covers.refl (a : Address) : a.Covers a := ⟨rfl, List.prefix_refl _⟩

theorem Covers.trans (first : a.Covers b) (second : b.Covers c) : a.Covers c :=
  ⟨first.1.trans second.1, first.2.trans second.2⟩

theorem Covers.antisymm (ab : a.Covers b) (ba : b.Covers a) : a = b := by
  obtain ⟨left, xs⟩ := a
  obtain ⟨right, ys⟩ := b
  exact congr (congrArg Address.mk ab.1) (ab.2.eq_of_length_le ba.2.length_le)

/-- The ancestors of a single path form a chain. -/
theorem Covers.linear (aSub : a.Covers c) (bSub : b.Covers c) : a.Covers b ∨ b.Covers a := by
  have same := aSub.1.trans bSub.1.symm
  exact (List.prefix_or_prefix_of_prefix aSub.2 bSub.2).imp (fun h => ⟨same, h⟩) (fun h => ⟨same.symm, h⟩)

theorem Incomparable.symm (d : a.Incomparable b) : b.Incomparable a := And.symm d

/-- Extending either sibling preserves incomparability. -/
theorem Incomparable.descend (d : a.Incomparable b) (sub : a.Covers c) : c.Incomparable b :=
  ⟨fun h => d.1 (sub.trans h), fun h => (sub.linear h).elim d.1 d.2⟩

/-- Shared overlap on addresses, independently of the ownership table. -/
def alias (a b : Address) : Bool :=
  decide (a.root = b.root) && aliases a.steps b.steps

theorem Covers.alias (h : a.Covers b) : a.alias b = true := by
  simp [Address.alias, h.1, Overlap.prefix_alias h.2]

theorem alias_symm (a b : Address) : a.alias b = b.alias a := by
  unfold alias Overlap.aliases
  by_cases same : a.root = b.root
  · simp [same, Overlap.compareSteps_symm a.steps b.steps]
  · simp [same, Ne.symm same]

end Address

/-- The two times stored in OwnPath. -/
structure Stamp where
  /-- Assigned just before pushing the id. -/
  enter : Nat
  /-- Assigned just before popping the id. -/
  leave : Nat
deriving DecidableEq, Repr

/-- Exactly the interval test in own_path_covers. -/
def Stamp.Contains (a b : Stamp) : Prop := a.enter ≤ b.enter ∧ b.leave ≤ a.leave

instance (a b : Stamp) : Decidable (a.Contains b) := by unfold Stamp.Contains; infer_instance

/-- Read-only projection of one row of the finalized path table. -/
structure Row where
  /-- Identity of the place. -/
  addr : Address
  /-- Result of the Euler traversal. -/
  stamp : Stamp
deriving DecidableEq

/-- Fast interval tests are used only after comparing the roots. -/
def Row.overlaps (a b : Row) : Bool :=
  if a.addr.root ≠ b.addr.root then false
  else if a.stamp.Contains b.stamp then true
  else if b.stamp.Contains a.stamp then true
  else aliases a.addr.steps b.addr.steps

/-- The two constant-time shortcuts must be justified by real prefix
relationships before they can replace the shared decision. -/
theorem Row.overlaps_eq {a b : Row}
    (ab : a.stamp.Contains b.stamp → a.addr.Covers b.addr)
    (ba : b.stamp.Contains a.stamp → b.addr.Covers a.addr) :
    a.overlaps b = a.addr.alias b.addr := by
  unfold overlaps
  split
  · rename_i diff
    simp [Address.alias, diff]
  · rename_i same
    split
    · exact (ab (by assumption)).alias.symm
    · split
      · rw [Address.alias_symm]
        exact (ba (by assumption)).alias.symm
      · simp [Address.alias, Decidable.not_not.mp same]

end Blood.Compiler.Own
