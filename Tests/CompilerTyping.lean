import Blood.Compiler.Typing
import Tests.Fixtures

namespace Blood.Compiler.Tests
open Fixtures

example : bodies.all Body.typed = true := by decide

-- A missing target, invalid branch condition or mismatched return register
-- are three independent reasons to reject a graph.
private def oneBlock (term : Term) : Body := { score with blocks := [⟨[], term⟩] }
example : (oneBlock (.jump 1)).routed = false := by decide
example : (oneBlock (.branch 1 0 0)).routed = true := by decide
example : (oneBlock (.branch 1 0 0)).typed = false := by decide
example : (oneBlock (.ret 0)).typed = false := by decide
example : (oneBlock (.ret 3)).typed = true := by decide
example : (oneBlock .unreachable).typed = false := by decide
example : { reader with result := 9 }.typed = false := by decide

-- The graph cannot claim that one field has two different types or change
-- the type of the arithmetic destination to that of the string field.
example : { score with projections := ⟨1, .field 1, 3⟩ :: score.projections }.typed = false := by
  decide
example : { score with temps := [2, 2, 3, 0] }.typed = false := by decide
example : { score with projections := [] }.typed = false := by decide
example : { getToken with types := [.unit, .named [0] false [], .named [1] false [], .view 1] }.typed
    = false := by decide
example : { pick with temps := [4, 2, 2, 2, 3] }.typed = false := by decide

-- Literal ranges and arithmetic arity are part of the operand check.
example : score.scalarOK (.int false 64) (.bits (2^64 - 1)) [] = true := by decide
example : score.scalarOK (.int false 64) (.bits (2^64)) [] = false := by decide
example : score.scalarOK .bool (.bits 2) [] = false := by decide
example : score.scalarOK (.int false 64) (.binary .add) [.temp 0] = false := by decide
example : score.scalarOK (.int false 64) (.binary .add) [.temp 0, .temp 1] = true := by decide
example : score.scalarOK .bool (.binary .lt) [.temp 0, .temp 1] = true := by decide
example : score.scalarOK (.int false 64) (.binary .lt) [.temp 0, .temp 1] = false := by decide

end Blood.Compiler.Tests
