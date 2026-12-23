import Blood.Compiler.Signature.Origins

namespace Blood.Compiler.Signature
open Overlap (Key)
open Std

variable {m : Mode} {src out : List ParamPath} {p : ParamPath}

/-- The output is precisely the minimal elements. This characterization
does not refer to the scan, allocation order, or sorting implementation. -/
theorem Canonical.minimal (ok : Canonical m out) (rep : Represents m src out) :
    p ∈ out ↔ p ∈ src ∧ ∀ q ∈ src, Subsumes m q p → q = p := by
  constructor
  · intro mem
    refine ⟨rep.origin _ mem, ?_⟩
    intro q prior hit
    obtain ⟨u, live, sub⟩ := rep.covers _ prior
    have eq := ok.separate live mem (sub.trans hit)
    subst u
    exact hit.antisymm sub
  · rintro ⟨old, small⟩
    obtain ⟨q, live, sub⟩ := rep.covers _ old
    exact small q (rep.origin q live) sub ▸ live

theorem includes_append (xs ys : List ParamPath) (m : Mode) (p : ParamPath) :
    Includes m (xs ++ ys) p ↔ Includes m xs p ∨ Includes m ys p := by
  simp only [Includes, List.mem_append]
  grind

namespace Origins

variable {a b : Origins}

/-- A previously promoted storage entry cannot become minimal when
another batch arrives. -/
theorem remains_promoted (old : p ∈ a.storage) (gone : p ∉ a.clean.storage) (b : Origins) :
    p ∉ (a.add b).clean.storage := by
  intro live
  apply gone
  have smaller := (((normal _).storage.minimal (storage_ok _)).mp live).2
  exact ((normal _).storage.minimal (storage_ok _)).mpr
    ⟨old, fun q mem => smaller q (List.mem_append_left _ mem)⟩

theorem merged_storage (a b : Origins) :
    (a.clean.add b).clean.storage = (a.add b).clean.storage := by
  apply (normal _).storage.unique (normal _).storage
  intro p
  rw [(storage_ok _).iff_includes, (storage_ok _).iff_includes]
  simp only [add, includes_append, (storage_ok a).iff_includes]

theorem merged_held (a b : Origins) :
    (a.clean.add b).clean.held = (a.add b).clean.held := by
  apply (normal _).held.unique (normal _).held
  intro p
  rw [held_iff, held_iff, merged_storage]
  change Includes _ (a.clean.held ++ b.held) p ∨
    (∃ q ∈ a.clean.storage ++ b.storage, _) ↔ Includes _ (a.held ++ b.held) p ∨
    (∃ q ∈ a.storage ++ b.storage, _)
  rw [includes_append, includes_append, held_iff]
  have old : ∀ q ∈ a.clean.storage, q ∈ a.storage := (storage_ok _).origin
  have drop : ∀ q ∈ a.storage, q ∉ a.clean.storage → q ∉ (a.add b).clean.storage :=
    fun _ mem gone => remains_promoted mem gone b
  simp only [List.mem_append]
  grind

/-- Merging a precomputed argument-level row is extensionally identical
to merging all original entries at once, including held promotions. -/
theorem incremental (a b : Origins) : (a.clean.add b).clean = (a.add b).clean :=
  (congrArg (fun xs => Origins.mk xs (a.clean.add b).clean.held) (merged_storage a b)).trans
    (congrArg (Origins.mk (a.add b).clean.storage) (merged_held a b))

end Origins

end Blood.Compiler.Signature
