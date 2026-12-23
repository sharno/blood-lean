import Blood.Compiler.Overlap.Source.Routines
import Blood.Compiler.Overlap.Typed

namespace Blood.Compiler.Overlap.Source
open Blood.Prove.Source (Environment Ref resolve)
open Blood.Prove.Source.Typed (Language Meaning Annotation Iteration iterate)

/-- Recover the ordinal representation from the bridge's unbounded
numbers. This coercion is used only on the alias path, where the number
is always erased, never to identify a temporary hole. -/
def restore : Step Nat → CfgStep
  | .field i => .field i
  | .payload v i => .payload v i
  | .index t => .index ⟨UInt32.ofNat t⟩
  | .deref => .deref
  | .unionField i => .unionField i

/-- View an exported slot as an argument of cfg_places_alias. -/
def location (p : Place) : Location .cfg := ⟨p.root, p.steps.map restore⟩

theorem restored_steps (p : Place) :
    (location p).steps.map (project .cfg) = p.steps.map Step.eraseIndex := by
  simp only [location, List.map_map]
  apply List.map_congr_left
  intro x _
  cases x <;> rfl

theorem projected_agreement (p q : Place) :
    invoke (places .cfg) scans (location p) (location q) = some (cfgAlias p q) := by
  rw [places_correct, restored_steps, restored_steps]
  rfl

/-- The BIR slot map need only preserve root equality for the places
being compared. A register map can merge distinct subscript values
because all such indices are erased by both alias checks. -/
theorem root_agreement {rename : Temp → UInt32} {a b : Location .cfg} {p q : Location .bir}
    (same : (a.root = b.root) ↔ (p.root = q.root))
    (left : Lowered rename a.steps p.steps) (right : Lowered rename b.steps q.steps) :
    invoke (places .bir) scans p q = invoke (places .cfg) scans a b := by
  have root : sameRoot .cfg a.root b.root = sameRoot .bir p.root q.root := by
    simp [sameRoot, same]
  rw [places_correct, places_correct, root]
  have eq : aliases (p.steps.map (project .bir)) (q.steps.map (project .bir)) =
      aliases (a.steps.map (project .cfg)) (b.steps.map (project .cfg)) :=
    chain_alias left right
  rw [eq]

end Blood.Compiler.Overlap.Source
