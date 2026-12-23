import Blood.Prove.Numeric.Elab
import Tests.Kernel.Trees

namespace Blood.Prove.Numeric.Kernel
open Blood.Surface.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- A fully parsed and elaborated declaration extends its environment
with exactly this implementation for every well-typed frame. -/
theorem install {lib : Library} {model : Procedure} {text : String}
    (code : model.header.Body) (computed : read lib model.header text = some code)
    (equivalent : ∀ env, code env = model.body env) :
    link lib text = some (model :: lib) := by
  rw [funext equivalent] at computed
  exact link_eq computed

/-- A comparison of the result of a short-circuit expression with its
ordinary Boolean value, used only after both operands are known total. -/
theorem and_then {α : Type} (x y : Bool) (next : Bool → Option α) :
    (if x then some y else some false).bind next = next (x && y) := by
  cases x <;> rfl

theorem or_else {α : Type} (x y : Bool) (next : Bool → Option α) :
    (if x then some true else some y).bind next = next (x || y) := by
  cases x <;> rfl

end Blood.Prove.Numeric.Kernel
