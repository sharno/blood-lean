import Blood.Surface.Parse
import Blood.Surface.Calls

namespace Blood.Surface.Tests

private def body (text : String) : Option Expr :=
  (parse ("priv fn check() { " ++ text ++ " }")).map Function.body

/-- The closing angle consumes only the leading byte of either
greedy token. In an expression both operators remain intact. -/
example :
    body "let v: Vec<Option<u32>> = xs; v" =
      some (.bind "v" (some (.app "Vec" (.app "Option" (.named "u32")))) (.var "xs") (.var "v")) ∧
    body "let m: Map<u32,Vec<u32>>=xs; m" =
      some (.bind "m" (some (.app2 "Map" (.named "u32") (.app "Vec" (.named "u32"))))
        (.var "xs") (.var "m")) ∧
    body "let v: Vec<u32>=xs; v" =
      some (.bind "v" (some (.app "Vec" (.named "u32"))) (.var "xs") (.var "v")) ∧
    body "x >> n >= y" = some (.binary .ge (.binary .shr (.var "x") (.var "n")) (.var "y")) ∧
    body "let v: Vec<Option<u32> = xs; v" = none := by decide +kernel

/-- The two names never cause a repeated call to the initializer.
The optional case retains the fallback as a distinct control path. -/
example :
    body "let (x, y) = probe(); (y, x)" =
      some (.bindPair "x" "y" (.call (.var "probe") .nil) (.pair (.var "y") (.var "x"))) ∧
    (body "let (x, y) = probe(); use(x, y)").map Expr.calls = some ["probe", "use"] ∧
    body "let .Some((i, done)) = pop() else { break }; done" =
      some (.unpackPair "i" "done" (.call (.var "pop") .nil) (.breakWith .skip) (.var "done")) ∧
    (body "let .Some((i, done)) = pop() else { return err() }; use(i)").map Expr.calls =
      some ["pop", "err", "use"] ∧
    body "let (x,) = probe(); x" = none := by decide +kernel

end Blood.Surface.Tests
