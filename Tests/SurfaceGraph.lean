import Tests.Surface
import Blood.Surface.Calls

namespace Blood.Surface.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- Both graph declarations and the two methods associated with their
sort key are complete parses, before evaluating the typed programs. -/
theorem graph_names :
    (parse (excerpt kernel 7 32)).map Function.name = some "dom_between_with" ∧
    (parse (excerpt kernel 45 53)).map Function.name = some "sort_rpo" ∧
    (parseImpl (excerpt kernel 39 42)).map (fun x => (x.1, x.2.1, x.2.2.map Function.name)) =
      some ("Ord", "RankedBlock", ["cmp", "unordered"]) := by decide +kernel

example : parseExpr "[a[i], b[j]]" =
    some (.vector (.cons (.index (.var "a") (.var "i"))
      (.cons (.index (.var "b") (.var "j")) .nil))) := by decide +kernel

example : (parseExpr "[g(x) for x in f()]").map Expr.calls = some ["f", "g"] := by decide +kernel
example : parseExpr "[x for x xs]" = none := by decide +kernel
example : parseExpr "[a,,b]" = none := by decide +kernel
example : parseExpr "[a,b" = none := by decide +kernel
example : parse "pub fn f(x: u64) -> u64 { while x }" = none := by decide +kernel
example : parse "pub fn f(x: u64) -> u64 { for i in 0.x { f(i) } x }" =
    none := by decide +kernel
example : parse "pub fn f(mut x: u64) -> u64 { for i in 0..x { f(i) } x }" =
    some ⟨.pub, "f", [("x", .mutable (.named "u64"))], .named "u64",
      .sequence (.rangeLoop "i" (.number "0") (.var "x")
        (.call (.var "f") (.cons (.var "i") .nil))) (.var "x")⟩ := by decide +kernel
example : parseImpl "impl std.Ord for T { fn test() -> bool { true } } extra" =
    none := by decide +kernel
example : parse "fn test() -> bool { true }" = none := by decide +kernel

end Blood.Surface.Tests
