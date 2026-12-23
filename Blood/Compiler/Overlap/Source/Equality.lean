import Blood.Compiler.Overlap.Source.Language

namespace Blood.Compiler.Overlap.Source
open Blood.Prove.Source (Environment Ref resolve)
open Blood.Prove.Source.Typed (Language Meaning Annotation Iteration iterate)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

/-- Both tag extractions have this form. The two subjects are resolved
at different lexical depths in the source. -/
def tagOf {Γ : Scope} (x : Term Γ .self) : Term Γ .byte :=
  .casesOf x <|
    .cons (.tag .field) (.lit (.tag 0)) <|
    .cons (.tag .variant) (.lit (.tag 1)) <|
    .cons (.tag .element) (.lit (.tag 2)) <|
    .cons (.tag .deref) (.lit (.tag 3)) <|
    .cons (.tag .unionField) (.lit (.tag 4)) .nil

/-- The custom Eq implementation in compiler/ir/facts.blood. -/
def equality : Routine (pair .self) .bool :=
  ⟨.method, "eq",
    .bind "ta" .explicit (tagOf (read "a")) <|
    .bind "tb" .explicit (tagOf (read "b")) <|
    .early (.two .tagsDiffer (read "ta") (read "tb")) (.lit (.truth false)) <|
    .value <| .casesOf (read "a") <|
      .cons (.selfField "x")
        (.ifLet (read "b") (.selfField "y") (.two .same (read "x") (read "y"))
          (.lit (.truth false))) <|
      .cons (.selfVariant "vx" "ix")
        (.ifLet (read "b") (.selfVariant "vy" "iy")
          (.both (.two .same (read "vx") (read "vy")) (.two .same (read "ix") (read "iy")))
          (.lit (.truth false))) <|
      .cons (.either (.tag .element) (.tag .deref)) (.lit (.truth true)) <|
      .cons (.selfUnion "x")
        (.ifLet (read "b") (.selfUnion "y") (.two .same (read "x") (read "y"))
          (.lit (.truth false))) .nil⟩

/-- The two cases yielding separation, plus the wildcard branch. -/
def splitStep : Routine (pair key) .bool :=
  ⟨.pub, "step_disjoint", .value <| .casesOf (.two .pair (read "a") (read "b")) <|
    .cons (.pair (.field "i") (.field "j")) (.two .different (read "i") (read "j")) <|
    .cons (.pair (.variant "v" "i") (.variant "w" "j"))
      (.either (.two .different (read "v") (read "w"))
               (.two .different (read "i") (read "j"))) <|
    .cons .any (.lit (.truth false)) .nil⟩

theorem equality_correct (deps : Imports) (x y : Key) :
    invoke equality deps x y = some (decide (x = y)) := by
  cases x <;> cases y <;> try rfl
  case field.field i j =>
    change some (decide (i = j)) = _
    simp
  case payload.payload v i w j =>
    change (if decide (v = w) then some (decide (i = j)) else some (decide (v = w))) = _
    by_cases h : v = w <;> simp [h]
  case unionField.unionField i j =>
    change some (decide (i = j)) = _
    simp

theorem split_correct (deps : Imports) (x y : Key) :
    invoke splitStep deps x y = some (disjoint x y) := by
  cases x <;> cases y <;> try rfl
  case payload.payload v i w j =>
    change (if decide (v ≠ w) then some (decide (v ≠ w)) else some (decide (i ≠ j))) = _
    by_cases h : v = w <;> simp [disjoint, h]

end Blood.Compiler.Overlap.Source
