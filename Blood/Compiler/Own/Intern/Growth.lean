import Blood.Compiler.Own.Intern.Index

namespace Blood.Compiler.Own
open Overlap (Key aliases)
namespace Intern

/-- The next ordinal, independent of depth-first order. -/
def nextId (d : Table) : Id := ⟨d.length⟩

/-- All old ids stay usable, and exactly one key is appended. -/
def Added (d e : Table) (new : PathKey) : Prop :=
  ∀ i p, atId e i = some p ↔ atId d i = some p ∨ i = nextId d ∧ p = new

variable {d e : Table} {new p : PathKey} {q : Request} {i : Id}

theorem Added.retain (more : Added d e new) (found : atId d i = some p) :
    atId e i = some p := (more i p).mpr (.inl found)

theorem Added.last (more : Added d e new) :
    atId e (nextId d) = some new := (more _ _).mpr (.inr ⟨rfl, rfl⟩)

/-- The only newly meaningful requests extend the new id. -/
theorem Added.target (more : Added d e new) :
    q.target e = some p ↔ q.target d = some p ∨
      ∃ x, q = .child (nextId d) x ∧ p = new.child x := by
  cases q with
  | root b => simp [Request.target]
  | child parent x =>
    simp only [Request.target, Option.map_eq_some_iff]
    constructor
    · rintro ⟨v, h, rfl⟩
      rcases (more parent v).mp h with old | ⟨rfl, rfl⟩
      · exact .inl ⟨v, old, rfl⟩
      · exact .inr ⟨x, rfl, rfl⟩
    · rintro (⟨v, old, rfl⟩ | ⟨y, eq, rfl⟩)
      · exact ⟨v, more.retain old, rfl⟩
      · cases eq
        exact ⟨new, more.last, rfl⟩

namespace Indexed

variable {lookup : Index}

/-- Keys and requests remain exact after extending either the root
cache or the edge map. In particular, no old path can have a newly
allocated parent, by prefix closure of the old vector. -/
theorem grow (ok : Indexed d lookup) (target : q.target d = some new)
    (miss : lookup q = none) (more : Added d e new) :
    Indexed e (insert lookup q (nextId d)) := by
  have absent := ok.absent target miss
  constructor
  · intro a b addr ha hb
    rcases (more a addr).mp ha with old | ⟨rfl, eq⟩ <;>
      rcases (more b addr).mp hb with other | ⟨rfl, eq'⟩
    · exact ok.unique old other
    · exact False.elim (absent a (eq' ▸ old))
    · exact False.elim (absent b (eq ▸ other))
    · rfl
  · intro i parent step h
    rcases (more i _).mp h with old | ⟨_, same⟩
    · obtain ⟨id, existing⟩ := ok.closed old
      exact ⟨id, more.retain existing⟩
    · rw [← same] at target
      cases q with
      | root b => simp [Request.target, PathKey.child] at target
      | child id projection =>
        obtain ⟨prior, read, equal⟩ := Option.map_eq_some_iff.mp target
        obtain ⟨rfl, rfl⟩ := PathKey.child_inj equal
        exact ⟨id, more.retain read⟩
  · intro req id
    constructor
    · intro found
      unfold insert at found
      split at found
      · rename_i eq
        subst req
        cases found
        exact ⟨new, more.target.mpr (.inl target), more.last⟩
      · obtain ⟨p, atReq, old⟩ := (ok.exactIndex req id).mp found
        exact ⟨p, more.target.mpr (.inl atReq), more.retain old⟩
    · rintro ⟨p, named, hit⟩
      rcases more.target.mp named with earlier | ⟨step, _, eq⟩
      · rcases (more _ _).mp hit with old | ⟨rfl, rfl⟩
        · have got := (ok.exactIndex req id).mpr ⟨p, earlier, old⟩
          have different : req ≠ q := by
            rintro rfl
            rw [miss] at got
            contradiction
          exact (ite_eq_right different).trans got
        · rw [ok.target_inj earlier target]
          simp [insert]
      · rcases (more _ _).mp hit with old | ⟨_, same⟩
        · obtain ⟨parent, source⟩ := ok.closed (eq ▸ old : atId d id = some (new.child step))
          exact False.elim (absent parent source)
        · exact False.elim (new.child_ne step (eq.symm.trans same))

end Indexed
end Intern
end Blood.Compiler.Own
