import Blood.Compiler.Own.Raw.Source.Root

namespace Blood.Compiler.Own.Raw.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Overlap (Key)
open Intern (Base base)
open Surface (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- Child call parameters after the mutable tree. -/
abbrev childArgs : language.Scope := [("up", .pathId), ("step", .step)]

/-- Cache key in scope before the conditional return. -/
abbrev keyed : language.Scope :=
  ("key", .edge) :: ("tree", .mutTree) :: childArgs

/-- Parent position and the new path vector are in scope. -/
abbrev copied : language.Scope := ("steps", .steps) :: ("ui", .size) :: keyed

/-- Parent fields captured in the order read by the source. -/
abbrev fields : language.Scope :=
  ("id", .pathId) :: ("linear_enum_ancestor", .bool) :: ("linear_ancestor", .bool) ::
  ("has_deref", .bool) :: ("has_element", .bool) :: ("root", .root) :: copied

/-- The child initializer populates both ancestor flags explicitly. -/
def childRecord : Record fields :=
  ⟨read "root", read "steps", .one .parent (read "up"), read "has_element", read "has_deref",
    read "linear_ancestor", some (read "linear_enum_ancestor"), .lit .zero, .lit .zero⟩

/-- Four distinct mutations, including a fresh construction of the
edge key at insertion time. -/
def installChild : Body fields :=
  .act (.pushPath (tree (by decide)) childRecord) <|
  .act (.pushList (tree (by decide)) (.lit .ids)) <|
  .act (.insert (tree (by decide)) (.two .pair (read "up") (read "step")) (read "id")) <|
  .act (.pushChild (tree (by decide)) (read "ui") (read "id")) <|
  .result (read "id")

/-- A repeated parent read is checked separately at every occurrence. -/
def parent {Γ : language.Scope}
    (t : (resolve "tree" Kind.mutTree Γ).isSome = true := by decide)
    (i : (resolve "ui" Kind.size Γ).isSome = true := by decide) : Term Γ .row :=
  .two .path (.one .paths (read "tree" t)) (read "ui" i)

/-- Stages between copying the projection and allocating the child. -/
def flags : Body copied :=
  .bind "root" .infer (.one .root (parent (by decide) (by decide))) <|
  .bind "has_element" .infer (.either (.one .element (parent (by decide) (by decide)))
    (.isTag (read "step") .element)) <|
  .bind "has_deref" .infer (.either (.one .deref (parent (by decide) (by decide)))
    (.isTag (read "step") .deref)) <|
  .bind "linear_ancestor" .infer (.one .linear (parent (by decide) (by decide))) <|
  .bind "linear_enum_ancestor" .infer (.one .linearEnum (parent (by decide) (by decide))) <|
  .bind "id" .explicit (.one .ordinal (.one .count (.one .paths (read "tree")))) installChild

/-- Cache miss copies the parent into a fresh local before appending. -/
def copy : Body keyed :=
  .bind "ui" .infer (.one .index (read "up")) <|
  .bind "steps" .explicit (.one .reserve
    (.two .add (.one .length (.one .steps (parent (by decide) (by decide)))) (.lit .one))) <|
  .act (.append (.head (name := "steps")) (.one .steps (parent (by decide) (by decide)))) <|
  .act (.push (.head (name := "steps")) (read "step")) flags

/-- Complete own_path_child. -/
def child : Function childArgs :=
  ⟨"own_path_child",
    .bind "key" .infer (.two .pair (read "up") (read "step")) <|
    .hit (.two .cloned (.one .edges (read "tree")) (read "key")) (read "value") copy⟩

end Blood.Compiler.Own.Raw.Source
