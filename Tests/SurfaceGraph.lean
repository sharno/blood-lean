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
example : parse "pub fn f(x: u64) -> u64 { for i in 0.. { f(i) }; x }" =
    none := by decide +kernel
-- A single dot before an identifier denotes field selection. Whether
-- that field is iterable is a type question.
example : (parse "pub fn f(t: Tree) { for i in t.x { f(i) } }").map Function.body =
    some (.forEach "i" (.field (.var "t") "x") (.call (.var "f") (.cons (.var "i") .nil))) :=
  by decide +kernel
example : parse "pub fn f(mut x: u64) -> u64 { for i in 0..x { f(i) }; x }" =
    some ⟨.pub, "f", [("x", .mutable (.named "u64"))], .named "u64",
      .sequence (.rangeLoop "i" none (.number "0") (.var "x")
        (.call (.var "f") (.cons (.var "i") .nil))) (.var "x")⟩ := by decide +kernel
example : parseImpl "impl std.Ord for T { fn test() -> bool { true } } extra" =
    none := by decide +kernel
example : parse "fn test() -> bool { true }" = none := by decide +kernel
example : parse "priv fn w(mut t: Tree) { t.paths[f()].tin = g() }" =
    some ⟨.priv, "w", [("t", .mutable (.named "Tree"))], .unit,
      .store (.field (.index (.field (.var "t") "paths") (.call (.var "f") .nil)) "tin")
        (.call (.var "g") .nil)⟩ := by decide +kernel
example : parse "priv fn w(mut t: Tree) { t.x[0] = }" = none := by decide +kernel
example : parse "priv fn w() { while c { let _ = s.pop() ? ? break } }" = none := by
  decide +kernel
example : parse "priv fn w() { while c { let x = s.pop() ?? break } }" = none := by
  decide +kernel

example : parse "priv fn w(move x: Map<K, V>) requires ok { add(mut ys, move x) }" =
    some ⟨.priv, "w", [("x", .moving (.app2 "Map" (.named "K") (.named "V")))], .unit,
      .requires (.var "ok") (.call (.var "add")
        (.cons (.byMut (.var "ys")) (.cons (.byMove (.var "x")) .nil)))⟩ := by decide +kernel
example : parse "priv fn w() { for i: u64 in 0..n { if a { return } } }" =
    some ⟨.priv, "w", [], .unit, .rangeLoop "i" (some (.named "u64")) (.number "0")
      (.var "n") (.branch (.var "a") (.leave .skip) .skip)⟩ := by decide +kernel
example : parse "priv fn w() { for i: u64 in 0.. { return } }" = none := by decide +kernel
example : parse "priv fn w() { let x = for i in a..b { break true } else { false }; x }" =
    some ⟨.priv, "w", [], .unit,
      .bind "x" none (.loopElse
        (.rangeLoop "i" none (.var "a") (.var "b") (.breakWith (.var "true")))
        (.var "false")) (.var "x")⟩ := by decide +kernel
example : parse "priv fn w() { let x = for i in a..b { break true }; x }" = none := by
  decide +kernel
example : (parse "priv fn w() { push<ParamPath>(mut v, make()) }").map
    (fun f => f.body.calls) = some ["push", "make"] := by decide +kernel

example : parseExpr "items.any(|e| same(e, x))" =
    some (.call (.field (.var "items") "any") (.cons (.lambda "e"
      (.call (.var "same") (.cons (.var "e") (.cons (.var "x") .nil)))) .nil)) := by
  decide +kernel
example : parseExpr "items.any(|e|)" = none := by decide +kernel
example : parseExpr "items.any(|e same(e,x))" = none := by decide +kernel
example : (parse "priv fn w() { for x in xs { if x { break } } }").map Function.body =
    some (.forEach "x" (.var "xs") (.branch (.var "x") (.breakWith .skip) .skip)) := by
  decide +kernel

example : parse "priv fn f(x: u32) fails { Size, Invalid } { check(x)?; fail Invalid }" =
    some ⟨.priv, "f", [("x", .named "u32")], .unit,
      .fails (.named "Size") [.named "Invalid"] (.sequence
        (.propagate (.call (.var "check") (.cons (.var "x") .nil))) (.raise (.var "Invalid")))⟩ :=
  by decide +kernel
example : (parse "priv fn f() fails { E } { check(arg())?; fail make() }").map
    (fun f => f.body.calls) = some ["check", "arg", "make"] := by decide +kernel
example : parse "priv fn w() fails {} { fail invalid }" = none := by decide +kernel
example : parse "priv fn w() fails { E } { fail }" = none := by decide +kernel
example : parse "priv fn w() fails { E } { f()? ? }" = none := by decide +kernel
example : parseExpr "if a && op is Store { place } && place.valid() { f()? }" =
    some (.branch (.binary .and (.binary .and (.var "a") (.isTag (.var "op")
      (.record (.var "Store") (.cons "place" (.var "place") .nil))))
      (.call (.field (.var "place") "valid") .nil)) (.propagate (.call (.var "f") .nil)) .skip) :=
  by decide +kernel

example : parse "priv fn f() -> u64 { let n = loop { match x { A => break y, B => continue } }; n }" =
    some ⟨.priv, "f", [], .named "u64", .bind "n" none (.forever (.casesOf (.var "x")
      (.cons (.var "A") (.breakWith (.var "y")) (.cons (.var "B") .next .nil)))) (.var "n")⟩ :=
  by decide +kernel
example : parse "priv fn f() { let n = loop { break y }" = none := by decide +kernel

example : (parse "priv fn f() { a[i()] += g() }").map (fun f => f.body.calls) =
    some ["i", "g"] := by decide +kernel
example : parse "priv fn f() { f() += 1 }" = none := by decide +kernel
example : parse "priv fn f() { a[i] + = 1 }" = none := by decide +kernel
example : (parse "priv fn f() { let .Some(k) = src() else { fail err() }; use(k) }").map
    (fun f => f.body.calls) = some ["src", "err", "use"] := by decide +kernel
example : (parse "priv fn f() { try { step()? } catch { E => { cleanup(); fail E } } }").map
    (fun f => f.body.calls) = some ["step", "cleanup"] := by decide +kernel
example : parse "priv fn f() { try { step()? } }" = none := by decide +kernel
example : (parse "priv fn f() { loop (i: u64 = init()) { continue(step(i)) } }").map
    (fun f => f.body.calls) = some ["init", "step"] := by decide +kernel
example : parse "priv fn f() { loop (i: u64 = 0) { continue() } }" = none := by decide +kernel

end Blood.Surface.Tests
