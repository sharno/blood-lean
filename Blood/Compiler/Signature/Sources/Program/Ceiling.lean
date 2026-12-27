import Blood.Compiler.Signature.Sources.Program.Dispatch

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

variable {lib : Code.Calls}

/-- Recover the path paired with an argument source by the caller.
Non-parameter sources are filtered before sg_source_covers. -/
def param : Source → ParamPath
  | .storage i ps | .held i ps => ⟨i, ps⟩

/-- A storage entry covers either argument source along its path.
A forwarded entry cannot authorize lending the argument's storage. -/
def Allows : Origin → Source → Prop
  | .storage p, x => Covers p (param x)
  | .held p, .held i ps => Covers p ⟨i, ps⟩
  | .held _, .storage .. | .typeSlot _, _ | .callableEnv _, _ | .scopedService _, _
  | .copiedReadOnly, _ => False

instance (pub : Origin) (x : Source) : Decidable (Allows pub x) := by
  cases pub <;> cases x <;> unfold Allows <;> infer_instance

private theorem input_test (ok : Code.Leaves lib) (a b : ParamPath) :
    (if decide (a.input = b.input) then lib .starts (a.steps, b.steps, ())
      else some (decide (a.input = b.input))) =
      some (decide (Covers a b)) := by
  rw [ok.starts]
  by_cases same : a.input = b.input
  · by_cases prefixOf : a.steps <+: b.steps
    · simp [same, prefixOf, show Covers a b from ⟨same, prefixOf⟩]
    · simp [same, prefixOf, show ¬ Covers a b from fun h => prefixOf h.prefixOf]
  · simp [same, show ¬ Covers a b from fun h => same h.same]

theorem run_covers (ok : Code.Leaves lib) (pub : Origin) (x : Source) :
    covers.body.run (meaning lib) (pub, embed x, param x, ()) =
      some (decide (Allows pub x)) := by
  cases pub with
  | storage p =>
    cases x with
    | held i ps | storage i ps => exact input_test ok p ⟨i, ps⟩
  | held p =>
    cases x with
    | storage => rfl
    | held i ps => exact input_test ok p ⟨i, ps⟩
  | typeSlot | callableEnv | scopedService | copiedReadOnly => cases x <;> rfl

theorem allows_refl (x : Source) : Allows (embed x) x := by
  cases x <;> exact Covers.refl _

theorem allows_trans {a : Origin} {b c : Source} (ab : Allows a b) (bc : Allows (embed b) c) :
    Allows a c := by
  cases a <;> cases b <;> cases c <;> simp only [Allows, param, embed] at * <;>
    first | contradiction | exact Covers.trans ab bc

end Blood.Compiler.Signature.Sources.Program
