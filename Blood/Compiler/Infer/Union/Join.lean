import Blood.Compiler.Infer.Union.Meaning

namespace Blood.Compiler.Infer.Rule
open Prove.Source.Typed.Control (Routine pureActions localOnly)

/-- The helper itself contains no imported calls. -/
abbrev isolated := localOnly (meaning fun _ _ => none)

/-- The literal-constraint helper as an ordered match on the pair. -/
def joinCode : Routine (pureActions language) joinArgs (some (.opt .kind)) where
  visibility := .priv
  name := "infer_join_kind"
  body := .result rfl <| .casesOf (.two .pair (read "parent") (read "child")) <|
    .cons .left (.one .present (read "k")) <|
    .cons .right (.one .present (read "k")) <|
    .cons .ints (.one .present (.call .int (.cons (read "high") (.cons (read "low") .nil)))) <|
    .cons .floats (.one .present (.call .float (.cons (read "bits") .nil))) <|
    .cons .mixed (.lit .absent) .nil

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem join_exact (p c : Constraint) :
    joinCode.run isolated 0 (p, c, ()) = some (p.join c) := by
  cases p <;> cases c <;> rfl

end Blood.Compiler.Infer.Rule
