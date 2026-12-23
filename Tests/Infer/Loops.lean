import Blood.Compiler.Infer.Trail.Actions

namespace Blood.Compiler.Infer.Tests
open Prove.Source.Typed.Control (Stmt)
open Program (actions localRuntime)

private abbrev Test := Stmt actions (some .size) []

/-- The continuation returns a different number to distinguish a loop
result from an early return. -/
private def bind (body : Test) : Test :=
  .bindLoop rfl "x" .infer body (.result rfl (.lit .one))

example : (bind (.yieldValue rfl (.lit .zero))).run localRuntime 1 () =
    some (.returned 1, ()) := rfl

example : (bind (.exitValue rfl (.lit .zero))).run localRuntime 1 () =
    some (.returned 0, ()) := rfl

example : (bind .stop).run localRuntime 1 () = none := rfl
example : (bind .next).run localRuntime 2 () = none := rfl
example : (bind .skip).run localRuntime 2 () = none := rfl
example : (bind (.yieldValue rfl (.lit .zero))).run localRuntime 0 () = none := rfl

/-- A unit loop cannot pass a value-bearing break to its caller. -/
example : (Stmt.forever (A := actions) (Γ := []) (r := some .size)
    (.yieldValue rfl (.lit .one))).run localRuntime 1 () = none := rfl

end Blood.Compiler.Infer.Tests
