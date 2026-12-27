import Blood.Prove.Source.Block

/-! Typed source trees for the four oracle functions in compiler/prove/witness_tests.blood.
The local indices are generated from names. A later text check uses these
same trees, including the order of all checks and all diagnostic offsets. -/
namespace Blood.Prove.Source
open Witness

/-- Arguments of witness_add_i64. -/
abbrev addArgs : Context := [("a", .i64), ("b", .i64)]

/-- Source body of witness_add_i64. -/
def addBody : Block .checked addArgs :=
  .letVar .inferred "s" (.wrap (var "a") (var "b")) <|
  .branch (.both
    (.test .same (.group (.test .ge (var "a") .nilCost))
                 (.group (.test .ge (var "b") .nilCost)))
    (.test .differs (.group (.test .ge (var "s") .nilCost))
                    (.group (.test .ge (var "a") .nilCost))))
    (.value .absent)
    (.value (.present (var "s")))

/-- Arguments of replay_diff_witness_scoped. -/
abbrev pathArgs : Context :=
  [("edges", .edges), ("active_len", .u64), ("node_limit", .u64),
   ("src", .u32), ("dst", .u32), ("bound", .i64), ("witness", .indices)]

/-- Local variables immediately before the for statement. -/
abbrev locals : Context := ("sum", .i64) :: ("cur", .u32) :: ("k", .u64) :: pathArgs

/-- Body of the for loop, including lookup of both vectors and the early
weight overflow return. -/
def iteration : Block .verdict (("i", .u64) :: locals) :=
  .letVar .inferred "ei" (.widen (.index (var "witness") (var "i"))) <|
  .when (.test .atLeast (var "ei") (var "active_len"))
    (.exit (.reject .edgeOutOfRange (var "i"))) <|
  .letVar .inferred "e" (.edge (var "edges") (var "ei")) <|
  .when (.either
      (.test .atLeast (.widen (.left (var "e"))) (var "node_limit"))
      (.test .atLeast (.widen (.right (var "e"))) (var "node_limit")))
    (.exit (.reject .nodeOutOfRange (var "i"))) <|
  .when (.test .different (.left (var "e")) (var "cur"))
    (.exit (.reject .brokenChain (var "i"))) <|
  .someElse "next_sum" (.add (var "sum") (.cost (var "e")))
    (.reject .weightOverflow (var "i")) <|
  put (t := .i64) "sum" (var "next_sum") <|
  put "cur" (.right (var "e")) .next

/-- The two exit checks and the returned sum. -/
def finished : Block .verdict locals :=
  .when (.test .different (var "cur") (var "dst"))
    (.exit (.reject .wrongDest (var "k"))) <|
  .when (.test .greater (var "sum") (var "bound"))
    (.exit (.reject .boundExceeded (var "k"))) <|
  .value (.valid (var "sum") (var "k"))

/-- The entire loop and its continuation. -/
def loop : Block .verdict locals := .range "i" (var "k") iteration finished

/-- Body of the scoped entry point. -/
def pathBody : Block .verdict pathArgs :=
  .when (.test .above (var "active_len") (.count (var "edges")))
    (.exit (.reject .edgeOutOfRange .zero)) <|
  .letVar .inferred "k" (.length (var "witness")) <|
  .when (.test .equal (var "k") .zero)
    (.when (.test .different (var "src") (var "dst"))
      (.exit (.reject .wrongDest .zero)) <|
     .when (.test .greater .nilCost (var "bound"))
      (.exit (.reject .emptyBoundExceeded .zero)) <|
     .exit (.valid .nilCost .zero)) <|
  .when (.either
      (.test .atLeast (.widen (var "src")) (var "node_limit"))
      (.test .atLeast (.widen (var "dst")) (var "node_limit")))
    (.exit (.reject .nodeOutOfRange .zero)) <|
  .letVar .inferred "cur" (var (t := .u32) "src") <|
  .letVar .inferred "sum" .nilCost <|
  loop

/-- Arguments of the Boolean wrapper. -/
abbrev checkArgs : Context :=
  [("edges", .edges), ("active_len", .u64), ("src", .u32), ("dst", .u32),
   ("bound", .i64), ("witness", .indices)]

/-- Body of replay_diff_witness. -/
def checkBody : Block .bool checkArgs :=
  .value (.success (.scoped (var "edges") (var "active_len") .max (var "src")
    (var "dst") (var "bound") (var "witness")))

/-- Arguments of the contradiction checker. -/
abbrev cycleArgs : Context :=
  [("edges", .edges), ("active_len", .u64), ("node_limit", .u64), ("witness", .indices)]

/-- Body of replay_neg_cycle_i64. -/
def cycleBody : Block .verdict cycleArgs :=
  .when (.test .above (var "active_len") (.count (var "edges")))
    (.exit (.reject .edgeOutOfRange .zero)) <|
  .when (.test .equal (.length (var "witness")) .zero)
    (.exit (.reject .cycleEmpty .zero)) <|
  .letVar .inferred "first_i" (.widen (.index (var "witness") .zero)) <|
  .when (.test .atLeast (var "first_i") (var "active_len"))
    (.exit (.reject .edgeOutOfRange .zero)) <|
  .letVar .inferred "start" (.left (.edge (var "edges") (var "first_i"))) <|
  .inspect (.scoped (var "edges") (var "active_len") (var "node_limit")
      (var "start") (var "start") .minusOne (var "witness"))
    (.valid (var "sum") (var "steps"))
    .wrongDest (.reject .cycleNotClosed (var "at"))
    .boundExceeded (.reject .cycleNotNegative (var "at"))
    (var "other")

/-- Before any declaration is available, both attempted calls get stuck. -/
def empty : Calls := ⟨fun _ _ => none, fun _ _ _ _ _ _ _ => none⟩

/-- Link the signed helper. -/
def arithmetic : Calls :=
  {empty with add := fun a b => addBody.eval empty (a, b, ())}

/-- Both wrappers can now invoke the earlier scoped checker. -/
def linked : Calls :=
  {arithmetic with
    replayPath := fun edges active limit src dst bound ids =>
      pathBody.eval arithmetic (edges, active, limit, src, dst, bound, ids, ())}

end Blood.Prove.Source
