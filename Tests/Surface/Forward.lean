import Blood.Surface.Parse
import Blood.Surface.Calls
import Blood.Prove.Source.Typed.Control.Fallible

namespace Blood.Surface.Tests

private def handlers (arms : String) : Option Expr :=
  parseExpr ("try { step()? } catch { " ++ arms ++ " }")

/-- The question mark on step and the one in the last handler play
different roles. The latter invokes no additional operation. -/
example :
    let run := Expr.propagate (.call (.var "step") .nil)
    handlers "_ => ?" = some (.handle run .forward) ∧
    handlers "_ => ?," = some (.handle run .forward) ∧
    handlers "E.Bad => recover(), _ => ?" =
      some (.handle run (.cons (.field (.var "E") "Bad") (.call (.var "recover") .nil) .forward)) ∧
    (handlers "E.Bad => recover(), _ => ?").map Expr.calls = some ["step", "recover"] := by
  decide +kernel

/-- A plain match, a named or guarded pattern and a nonfinal wildcard
cannot re-raise a caught value this way. -/
example :
    parseExpr "match x { _ => ? }" = none ∧
    handlers "e => ?" = none ∧ handlers "E.Bad => ?" = none ∧
    handlers "_ if keep => ?" = none ∧ handlers "_ => ?, E.Bad => y" = none ∧
    handlers "_ => ? _ => ?" = none ∧ parseExpr "?" = none := by decide +kernel

/-- A parameterized loop used for effects can be followed by a result.
Its explicit continue argument remains inside the loop. -/
example :
    (parse "priv fn f() { loop (i: u64 = 0) { continue(i + 1) } finish() }").map Function.body =
      some (.sequence (.iterate "i" (some (.named "u64")) (.number "0")
        (.recur (.binary .add (.var "i") (.number "1")))) (.call (.var "finish") .nil)) := by
  decide +kernel

end Blood.Surface.Tests
