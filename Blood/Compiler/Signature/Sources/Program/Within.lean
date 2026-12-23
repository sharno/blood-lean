import Blood.Compiler.Signature.Sources.Program.Ceiling

namespace Blood.Compiler.Signature.Sources.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Routine Alternatives unbind forList resume thenDo)
open Prove.Source.Typed (prepend)

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

/-- Each parameter source has a published upper bound. The caller
of sg_source_covers checks this separately for each escape destination. -/
def Within (xs pub : List Origin) : Prop :=
  ∀ x : Source, embed x ∈ xs → ∃ bound ∈ pub, Allows bound x

variable {xs pub other : List Origin}

theorem within_refl (xs : List Origin) : Within xs xs :=
  fun x mem => ⟨_, mem, allows_refl x⟩

theorem Within.trans (ab : Within xs pub) (bc : Within pub other) : Within xs other := by
  intro x mem
  obtain ⟨mid, present, covered⟩ := ab x mem
  cases mid with
  | storage p =>
    obtain ⟨top, inTop, le⟩ := bc (.storage p.input p.steps) present
    exact ⟨_, inTop, allows_trans le covered⟩
  | held p =>
    obtain ⟨top, inTop, le⟩ := bc (.held p.input p.steps) present
    exact ⟨_, inTop, allows_trans le covered⟩
  | typeSlot | callableEnv | scopedService => cases x <;> exact False.elim covered

/-- Every parameter origin in the input has a representative in
the output, even when the exact storage path was discarded. -/
theorem represented (xs : List Origin) : Within xs (normalize xs) := by
  intro x mem
  have kept := preserved mem
  cases x with
  | storage i ps =>
    obtain ⟨p, memberOf, pre⟩ := kept.1
    exact ⟨.storage p, (member _ _).mp memberOf, pre.toCovers⟩
  | held i ps =>
    obtain ⟨p, memberOf, pre⟩ := kept
    exact ⟨.held p, (member _ _).mp memberOf, pre.toCovers⟩

/-- Conversely, a new held path is authorized by the original
storage path whose projection was promoted. -/
theorem authorized (xs : List Origin) : Within (normalize xs) xs := by
  intro x inRow
  rw [normalize, emit_member] at inRow
  let a := (Groups.collect xs).args
  cases x with
  | storage i ps =>
    have old := (Origins.storage_ok a).origin ⟨i, ps⟩ inRow
    exact ⟨.storage ⟨i, ps⟩, (member _ _).mp old, Covers.refl _⟩
  | held i ps =>
    have included : Includes .through a.clean.held ⟨i, ps⟩ :=
      ⟨_, inRow, .refl _ _⟩
    rcases (Origins.held_iff a _).mp included with
      ⟨q, inHeld, covers⟩ | ⟨q, inStorage, _, covers⟩
    · exact ⟨.held q, (member _ _).mp inHeld, covers.toCovers⟩
    · exact ⟨.storage q, (member _ _).mp inStorage, covers.toCovers⟩

/-- Normalization on either side leaves the parameter escape decision
unchanged for every published row. -/
theorem within_normalize (xs pub : List Origin) :
    Within (normalize xs) (normalize pub) ↔ Within xs pub :=
  ⟨fun h => ((represented xs).trans h).trans (authorized pub),
    fun h => ((authorized xs).trans h).trans (represented pub)⟩

end Blood.Compiler.Signature.Sources.Program
