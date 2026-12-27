import Blood.Compiler.Signature.Sources.Program.Actions

namespace Blood.Compiler.Signature.Sources.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Overlap (Key)
open Surface (Expr)

/-- Formal parameter order of sg_sort_source. -/
abbrev classifier : Scope :=
  [("s", .origin), ("storage", .paths), ("held", .paths), ("type_slots", .paths),
    ("call_envs", .paths), ("services", .services)]

/-- Read the two bound fields from a path alternative. -/
def boundPath (tag : Tag) : Term (fields tag ++ classifier) .path :=
  .two .path (read tag.field (by cases tag <;> rfl))
    (.one .cloneSteps (read "steps" (by cases tag <;> rfl)))

/-- Five branches append to a buffer. The remaining arm leaves them alone. -/
def classify : Proc classifier where
  visibility := .priv
  name := "sg_sort_source"
  passing
    | "s" => .value
    | _ => .mutable
  body :=
    .matchOn (read "s") <|
    .cons (.path .storage) (.act (.push .path (ref "storage") (boundPath .storage))) <|
    .cons (.path .held) (.act (.push .path (ref "held") (boundPath .held))) <|
    .cons (.path .slot) (.act (.push .path (ref "type_slots") (boundPath .slot))) <|
    .cons (.path .capture) (.act (.push .path (ref "call_envs") (boundPath .capture))) <|
    .cons .service (.act (.push .service (ref "services") (read "slot"))) <|
    .cons .copied (.act .unitValue) .nil

/-- Immutable compiler declarations use the same mutable vocabulary
with an explicit return type. -/
abbrev Query (Γ : Scope) (k : Kind) := Prove.Source.Typed.Control.Routine actions Γ (some k)

/-- The same statement emits argument paths in the conversion loop
and all four categories in the final serialization loops. -/
def emitPath {r : Option Kind} {Γ : Scope} (tag : Tag) :
    Stmt actions r (("p", .path) :: ("out", .origins) :: Γ) :=
  .act (.push .origin (ref "out") (.two (.make tag)
    (.one .input (read "p")) (.one .cloneSteps (.one .steps (read "p")))))

/-- Rebuild one storage source per argument path. -/
def params : Query [("paths", .paths)] .origins where
  visibility := .priv
  name := "sg_param_sources"
  body :=
    .bind "out" .explicit (.lit .origins) <|
    .seq (.each "p" .path (read "paths") (emitPath .storage))
      (.result rfl (read "out"))

/-- Publication checks an inferred source against a declared bound. -/
abbrev ceiling : Scope := [("pub_src", .origin), ("sig_src", .origin), ("sig_path", .path)]

private def sameInput (tag : Tag) : Term (fields tag ++ ceiling) .bool :=
  .two .same (read tag.field (by cases tag <;> rfl))
    (.one .input (read "sig_path" (by cases tag <;> rfl)))

/-- Compare both kinds of parameter sources by the same step prefix.
A published Held can only cover a Held result. -/
def covers : Prove.Source.Typed.Function language ceiling .bool :=
  ⟨.priv, "sg_source_covers",
    .matchOn (read "pub_src") <|
    .cons (.path .storage) (.value (.both (sameInput .storage)
      (.call .starts (.cons (read "steps") (.cons (.one .steps (read "sig_path")) .nil))))) <|
    .cons (.path .held) (.value (.both
      (.both (.isTag (read "sig_src") .isHeld) (sameInput .held))
      (.call .starts (.cons (read "steps") (.cons (.one .steps (read "sig_path")) .nil))))) <|
    .cons .any (.value (.two .equals (read "pub_src") (read "sig_src"))) .nil⟩

end Blood.Compiler.Signature.Sources.Program
