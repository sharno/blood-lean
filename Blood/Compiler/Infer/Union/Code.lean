import Blood.Compiler.Infer.Union.Actions

namespace Blood.Compiler.Infer.Rule
open Prove.Source.Typed.Control (Fallible Stmt Passing)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Fallible blocks share the same error type throughout inference. -/
abbrev Block := Fallible actions .error
/-- Parameters of InferTable.union_vars. -/
abbrev args : Scope := [("inf", .arena), ("a", .var), ("b", .var)]
/-- Both lookup results are kept even when the second call compressed a path. -/
abbrev roots : Scope := [("rb", .var), ("ra", .var)] ++ args
/-- The checked offsets in original argument order. -/
abbrev positions : Scope := [("ib", .size), ("ia", .size)] ++ roots
/-- Rank-order decisions shared by the match and the writes. -/
abbrev ranked : Scope := [("bump_rank", .bool), ("child_i", .size), ("parent_i", .size),
  ("parent_id", .var), ("a_loses", .bool)] ++ positions
/-- Locals of the unbound parent branch. -/
abbrev parent : Scope := [("site", .site), ("origin", .origin), ("pk", .kind)] ++ ranked
/-- Both numeric kinds visible in the matching child branch. -/
abbrev child : Scope := ("ck", Kind.kind) :: parent
/-- The possible new slot is now in scope. -/
abbrev writes : Scope := ("next_parent", Kind.opt .slot) :: ranked

/-- Diagnostic recovery looks at the original index. -/
def diagnostic {Γ : Scope} (names : Term Γ (.vec .ty)) (i : Term Γ .size) : Term Γ .ty :=
  .choose (.two .lt i (.one .len names)) (.two .get names i) (.one .ofIndex (.lit .zero))

/-- The absent join escapes both nested value expressions. -/
def mismatch : Block child (some (.opt .slot)) :=
  .bind "left" .explicit (.value (diagnostic (.one .tys (read "inf")) (read "ia"))) <|
  .bind "right" .explicit (.value (diagnostic (.one .tys (read "inf")) (read "ib"))) <|
  .raise (.call .mismatch (.cons (read "left") (.cons (read "right") .nil)))

/-- Compute the prospective parent label before making any write. -/
def labels : Block child (some (.opt .slot)) :=
  .unpack "joined" .some (.call .join (.cons (read "pk") (.cons (read "ck") .nil))) mismatch <|
  .value (.choose (.two .equal (read "joined") (read "pk")) (.lit .absent)
    (.one .present (.call .unbound
      (.cons (read "site") (.cons (read "origin") (.cons (read "joined") .nil))))))

/-- Only an unbound/unbound pair invokes the kind helper. -/
def selectParent : Block ranked (some (.opt .slot)) :=
  .matchTwo (.two .get (.one .slots (read "inf")) (read "parent_i")) .parent
    (.matchTwo (.two .get (.one .slots (read "inf")) (read "child_i")) .child labels
      .other (.value (.lit .absent)))
    .other (.value (.lit .absent))

/-- One snapshot of the original parent row, before changing either field. -/
def saved : Term writes .undo :=
  .call .undo <| .cons (read "parent_i") <|
    .cons (.two .get (.one .slots (read "inf")) (read "parent_i")) <|
    .cons (.two .get (.one .ranks (read "inf")) (read "parent_i")) .nil

/-- Execute the three parent operations in their source order. -/
def updateParent : Stmt actions none writes :=
  .whenTrue (.either (.isTag (read "next_parent") .hasSlot) (read "bump_rank")) <|
  .seq (.whenTrue (.two .ne (.one .len (.one .marks (read "inf"))) (.lit .zero))
    (.act (.save dest saved))) <|
  .seq (.whenLet (read "next_parent") .slot (.act (.slot dest (read "parent_i") (read "slot")))) <|
  .whenTrue (read "bump_rank") (.act (.addRank dest (read "parent_i") (.lit .one)))

/-- Redirect the losing child only after a successful kind join. -/
def updateRows : Block writes none :=
  .seq (.plain updateParent) (.act (.setSlot dest (read "child_i") (.one .link (read "parent_id"))))

/-- The initializer can fail before the continuation observes a result. -/
def finish : Block ranked none :=
  .bind "next_parent" .explicit selectParent updateRows

/-- Tie-breaking and rank comparison are evaluated on the original rows. -/
def compareRanks : Block positions none :=
  .bind "a_loses" .infer (.value (.two .lower
    (.two .get (.one .ranks (read "inf")) (read "ia"))
    (.two .get (.one .ranks (read "inf")) (read "ib")))) <|
  .bind "parent_id" .infer (.value (.choose (read "a_loses") (read (k := .var) "rb") (read "ra"))) <|
  .bind "parent_i" .infer (.value (.choose (read "a_loses") (read (k := .size) "ib") (read "ia"))) <|
  .bind "child_i" .infer (.value (.choose (read "a_loses") (read (k := .size) "ia") (read "ib"))) <|
  .bind "bump_rank" .infer (.value (.two .tie
    (.two .get (.one .ranks (read "inf")) (read "ia"))
    (.two .get (.one .ranks (read "inf")) (read "ib")))) finish

/-- The checks use both columns before doing any indexed reads. -/
def missing : Term positions .bool :=
  .either (.either (.either
    (.two .ge (read "ia") (.one .len (.one .slots (read "inf"))))
    (.two .ge (read "ib") (.one .len (.one .slots (read "inf")))))
    (.two .ge (read "ia") (.one .len (.one .ranks (read "inf")))))
    (.two .ge (read "ib") (.one .len (.one .ranks (read "inf"))))

/-- Equal roots and malformed lengths are successful early returns. -/
def checkedRoots : Block roots none :=
  .leaveIf (.two .same (read "ra") (read "rb")) <|
  .bind "ia" .infer (.value (.one .index (read "ra"))) <|
  .bind "ib" .infer (.value (.one .index (read "rb"))) <|
  .leaveIf missing compareRanks

/-- Complete body, including both calls to the source-level lookup. -/
def unionCode : Block args none :=
  .bind "ra" .infer (.act (.find dest (read "a"))) <|
  .bind "rb" .infer (.act (.find dest (read "b"))) checkedRoots

/-- The two variable arguments are passed by value. -/
def passing (name : String) : Passing := if name = "inf" then .mutable else .value

end Blood.Compiler.Infer.Rule
