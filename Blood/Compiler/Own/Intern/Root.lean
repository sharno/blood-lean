import Blood.Compiler.Own.Intern.Batch

namespace Blood.Compiler.Own
open Overlap (Key aliases)
namespace Intern

variable {f : Forest} {a b : Address} {n : Node} {t : Pool} {i j : Id}

private theorem same_root (links : f.Linked (some a)) (hit : n ∈ f.nodes) :
    n.addr.root = a.root := (links.below hit).1.1.symm

/-- A vertex has an empty path with the same *stored* root, without any
appeal to the arena normalization used to find the root. -/
theorem base_member (links : f.Linked none) (hit : n ∈ f.nodes) :
    ∃ m ∈ f.nodes, m.addr = ⟨n.addr.root, []⟩ := by
  induction f with
  | nil => cases hit
  | cons m sub rest _ il =>
    obtain ⟨edge, down, side⟩ := links
    have empty : m.addr.steps = [] := edge
    have shape : m.addr = ⟨m.addr.root, []⟩ := by rw [← empty]
    simp only [Forest.nodes, List.mem_cons, List.mem_append] at hit ⊢
    rcases hit with rfl | child | other
    · exact ⟨_, .inl rfl, shape⟩
    · exact ⟨m, .inl rfl, by rw [same_root down child]; exact shape⟩
    · obtain ⟨r, member, eq⟩ := il side other
      exact ⟨r, .inr (.inr member), eq⟩

theorem Well.has_root (ok : Well t) (hit : stores t i a) :
    ∃ k, stores t k ⟨a.root, []⟩ := by
  obtain ⟨cell, read, rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨tree, layout⟩ := ok.layout
  obtain ⟨m, mem, eq⟩ := base_member layout.linked (Layout.present layout read)
  obtain ⟨_, found⟩ := Valid.stored layout.stored mem
  exact ⟨m.id, by simp [stores, found, eq]⟩

/-- Equal canonical roots in a valid table always have equal stored
roots. Even the shared arena slot cannot change its stored block tag. -/
theorem Well.same_base (ok : Well t) (l : stores t i a) (r : stores t j b) :
    a.root = b.root ↔ base a.root = base b.root := by
  refine ⟨congrArg base, ?_⟩
  intro eq
  obtain ⟨x, rx⟩ := ok.has_root l
  obtain ⟨y, ry⟩ := ok.has_root r
  have same : key ⟨a.root, []⟩ = key ⟨b.root, []⟩ := congrArg (fun x => PathKey.mk x []) eq
  have both := rx.key_eq
  rw [same] at both
  have ids := ok.index.unique both ry.key_eq
  subst y
  exact (Address.mk.inj (Option.some.inj (rx.symm.trans ry))).1

/-- Prefix in the key space actually used for interning. -/
def PathKey.Covers (p q : PathKey) : Prop := p.object = q.object ∧ p.steps <+: q.steps

instance (p q : PathKey) : Decidable (p.Covers q) := by unfold PathKey.Covers; infer_instance

/-- The shared classifier applied to two requests under the arena rule. -/
def PathKey.alias (p q : PathKey) : Bool :=
  decide (p.object = q.object) && aliases p.steps q.steps

theorem Well.covers (ok : Well t) (l : stores t i a) (r : stores t j b) :
    a.Covers b ↔ (key a).Covers (key b) :=
  and_congr (ok.same_base l r) Iff.rfl

theorem Well.alias (ok : Well t) (l : stores t i a) (r : stores t j b) :
    a.alias b = (key a).alias (key b) := by
  by_cases h : a.root = b.root <;> simp [Address.alias, PathKey.alias, key, ← ok.same_base l r, h]

/-- If the unnormalized address comparison sees a possible overlap,
coalescing arenas cannot turn it into a disjoint decision. -/
theorem preserves_alias (yes : a.alias b = true) : (key a).alias (key b) = true := by
  obtain ⟨same, overlap⟩ := Bool.and_eq_true_iff.mp yes
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (congrArg base (of_decide_eq_true same)), overlap⟩

/-- If blocks are not conflated, the two query answers are identical. -/
theorem agrees (separate : base a.root = base b.root → a.root = b.root) :
    ((key a).Covers (key b) ↔ a.Covers b) ∧ (key a).alias (key b) = a.alias b := by
  have eq : base a.root = base b.root ↔ a.root = b.root := ⟨separate, congrArg base⟩
  simp only [PathKey.Covers, PathKey.alias, Address.Covers, Address.alias, key, eq, iff_self,
    and_self]

end Intern
end Blood.Compiler.Own
