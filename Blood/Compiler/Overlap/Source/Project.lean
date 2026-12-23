import Blood.Compiler.Overlap.Source.Equality

namespace Blood.Compiler.Overlap.Source
open Blood.Prove.Source (Environment Ref resolve)
open Blood.Prove.Source.Typed (Language Meaning Annotation Iteration iterate)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The two source declarations use different names for the input. -/
def parameter : Side → String
  | .cfg => "step"
  | .bir => "proj"

/-- The exact signature for a unary projection helper. -/
abbrev arg (s : Side) : Scope := [(parameter s, .step (.raw s))]

/-- Erase just the temporary of an element. -/
def cfgStep : Routine (arg .cfg) key :=
  ⟨.pub, "cfg_step", .value <| .casesOf (read "step") <|
    .cons .cfgField (.one .field (read "index")) <|
    .cons .cfgVariant (.two .variant (read "variant") (read "index")) <|
    .cons (.cfgTag .element) (.lit .element) <|
    .cons (.cfgTag .deref) (.lit .deref) <|
    .cons .cfgUnion (.one .unionField (read "index")) .nil⟩

/-- Narrow the BIR field number in each structural case. -/
def birStep : Routine (arg .bir) key :=
  ⟨.pub, "bir_step", .value <| .casesOf (read "proj") <|
    .cons .birField (.one .field (.one .ordinal (read "field_idx"))) <|
    .cons .birVariant (.two .variant (read "variant_idx") (.one .ordinal (read "field_idx"))) <|
    .cons (.birTag .element) (.lit .element) <|
    .cons (.birTag .deref) (.lit .deref) <|
    .cons .birUnion (.one .unionField (.one .ordinal (read "field_idx"))) .nil⟩

/-- The source's four remaining BIR cases, in their original order. -/
def birOthers : Pattern (.step (.raw .bir)) [] :=
  .either (.either (.either (.birTag .field) (.birTag .variant)) (.birTag .deref))
    (.birTag .unionField)

/-- The source's four remaining CFG cases, in their original order. -/
def cfgOthers : Pattern (.step (.raw .cfg)) [] :=
  .either (.either (.either (.cfgTag .field) (.cfgTag .variant)) (.cfgTag .deref))
    (.cfgTag .unionField)

/-- The BIR index survives projection only in the hole vocabulary. -/
def birHoleStep : Routine (arg .bir) .hole :=
  ⟨.pub, "bir_hole_step",
    .bind "index" .infer
      (.casesOf (read "proj") <|
        .cons .birIndex (.one .present (read "index")) <|
        .cons birOthers (.lit .absent) .nil) <|
    .value (.two .hole (.one (.project (s := .bir)) (read "proj")) (read "index"))⟩

/-- The CFG element carries an ordinal, not a BIR register. -/
def cfgHoleStep : Routine (arg .cfg) .hole :=
  ⟨.pub, "cfg_hole_step",
    .bind "index" .explicit
      (.casesOf (read "step") <|
        .cons .cfgIndex (.one .present (.one .narrow (.one .index (read "at")))) <|
        .cons cfgOthers (.lit .absent) .nil) <|
    .value (.two .hole (.one (.project (s := .cfg)) (read "step")) (read "index"))⟩

/-- First compare the alias key, then the index option. -/
def holeEq : Routine (pair .hole) .bool :=
  ⟨.pub, "hole_step_eq", .value
    (.both (.two .equal (.one .base (read "a")) (.one .base (read "b")))
      (.two .registers (.one .register (read "a")) (.one .register (read "b"))))⟩

/-- The helper selected by each source vocabulary. -/
def projectStep : (s : Side) → Routine (arg s) key
  | .cfg => cfgStep
  | .bir => birStep

/-- An implementation-independent description of each projection. -/
def project : (s : Side) → (Chain.raw s).Step → Key
  | .cfg, x => x.eraseIndex
  | .bir, x => x.project

theorem project_correct (deps : Imports) (s : Side) (x : (Chain.raw s).Step) :
    (projectStep s).body.run (meaning deps) (x, ()) = some (project s x) := by
  cases s <;> cases x <;> rfl

/-- The first layer of definitions, loaded without any other calls. -/
def leaves : Imports :=
  { empty with
    eq := invoke equality empty
    split := invoke splitStep empty
    project := fun s x => (projectStep s).body.run (meaning empty) (x, ()) }

theorem cfgHole_correct (s : CfgStep) :
    cfgHoleStep.body.run (meaning leaves) (s, ()) = some (cfgHole s) := by
  cases s <;> try rfl
  case index reg =>
    change some (Hole.mk .element (some (UInt32.ofNat reg.raw.toNat))) =
      some (Hole.mk .element (some reg.raw))
    simp

theorem birHole_correct (s : Bir) :
    birHoleStep.body.run (meaning leaves) (s, ()) = some (birHole s) := by
  cases s <;> rfl

theorem holeEq_correct (a b : Hole) :
    invoke holeEq leaves a b = some (decide (a = b)) := by
  change ((invoke equality empty a.key b.key).bind fun v =>
      if v then some (decide (a.index = b.index)) else some v) = _
  rw [equality_correct]
  obtain ⟨x, i⟩ := a
  obtain ⟨y, j⟩ := b
  by_cases eq : x = y <;> simp [eq]

end Blood.Compiler.Overlap.Source
