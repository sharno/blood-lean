import Blood.Compiler.Types.Program.Binders

namespace Blood.Compiler.Types.Program

/-- Two independent type arenas and their raw IDs. -/
abbrev stepArgs : Scope :=
  [("a", .table), ("x", .tid), ("b", .table), ("y", .tid), ("rule", .rule .ir)]

/-- Both indices and the view rule are in scope before dispatch. -/
abbrev stepScope : Scope :=
  [("collapse", .bool), ("yi", .size), ("xi", .size)] ++ stepArgs

/-- A match on two nodes producing a comparison instruction. -/
abbrev Arms := Choices stepScope .pair .answer

/-- Form a nested comparison instruction with three named fields. -/
def descend {Γ : Scope} (x y : Term Γ .tid) (r : Term Γ (.rule .ir)) : Term Γ .answer :=
  .call .kid (.cons x (.cons y (.cons r .nil)))

/-- Compare callable binders before handing the caller any children. -/
def compatible {Γ : Scope} (ps qs : Term Γ .params) : Term Γ .bool :=
  .call .binders (.cons ps (.cons qs .nil))

/-- Include the result after every parameter. -/
def functionCount {Γ : Scope} (ps : Term Γ .params) : Term Γ .answer :=
  .call .kids (.cons (.two .plus (.one .paramCount ps) (.lit .one)) .nil)

/-- Final branch. Even two equal raw inference variables miss the leaf check. -/
def fallback : Arms :=
  .cons (.pair (.whole "l") (.whole "r"))
    (.choose (.both (.two .eqNode (read "l") (read "r"))
      (.call .leaf (.cons (read "l") .nil))) (.lit .same) (.lit .differ)) .nil

/-- Signature modes and failure forwarding are part of the compared head. -/
def groups : Arms :=
  .cons (.pair (.items "xs") (.items "ys"))
    (.choose (.two .eqSize (.one .count (read "xs")) (.one .count (read "ys")))
      (.call .kids (.cons (.one .count (read "xs")) .nil)) (.lit .differ)) <|
  .cons (.pair (.params "ps") (.params "qs"))
    (.choose (compatible (read "ps") (read "qs")) (functionCount (read "ps")) (.lit .differ)) <|
  .cons (.pair (.closure "ps" "f") (.closure "qs" "g"))
    (.choose (.both (.two .eqFlag (read "f") (read "g")) (compatible (read "ps") (read "qs")))
      (functionCount (read "ps")) (.lit .differ)) fallback

/-- A length or width mismatch is an immediate rejection. -/
def sized : Arms :=
  .cons (.pair (.array "m" "e") (.array "k" "f"))
    (.choose (.two .eqWord (read "m") (read "k"))
      (descend (read "e") (read "f") (.lit (.rule .ir .exact))) (.lit .differ)) <|
  .cons (.pair (.simd "e" "m") (.simd "f" "k"))
    (.choose (.two .eqWord (read "m") (read "k"))
      (descend (read "e") (read "f") (.lit (.rule .ir .exact))) (.lit .differ)) groups

/-- Paired views precede both unilateral guarded arms. -/
def references : Arms :=
  .cons (.pair (.elem .slice "e") (.elem .slice "f"))
    (descend (read "e") (read "f") (.lit (.rule .ir .exact))) <|
  .cons (.pair (.elem .buf "e") (.elem .buf "f"))
    (descend (read "e") (read "f") (.lit (.rule .ir .exact))) <|
  .cons (.pair (.elem .view "e") (.elem .view "f"))
    (descend (read "e") (read "f") (read "rule")) <|
  .guarded (.pair (.elem .view "e") .any) (read "collapse")
    (descend (read "e") (read "y") (read "rule")) <|
  .guarded (.pair .any (.elem .view "f")) (read "collapse")
    (descend (read "x") (read "f") (read "rule")) <|
  .cons (.pair (.elem .mut "e") (.elem .mut "f"))
    (descend (read "e") (read "f") (.lit (.rule .ir .exact))) sized

/-- A nominal head always leaves the path check to the caller. -/
def arms : Arms :=
  .cons (.pair (.args "xs" .rest) (.args "ys" .rest))
    (.choose (.two .eqSize (.one .count (read "xs")) (.one .count (read "ys")))
      (.call .nominal (.cons (.one .count (read "xs")) .nil)) (.lit .differ)) <|
  .cons (.pair (.index "v") (.index "w"))
    (.choose (.two .eqWord (read "v") (read "w"))
      (.call .nominal (.cons (.lit .zero) .nil)) (.lit .differ)) references

/-- Full typed syntax of `ty_step`. -/
def compare : Query stepArgs .answer :=
  ⟨.pub, "ty_step", .bind "xi" .infer (.one .index (read "x")) <|
    .bind "yi" .infer (.one .index (read "y")) <|
    .value <| .choose (.either (beyond (read "a") (read "xi")) (beyond (read "b") (read "yi")))
      (.lit .differ) <|
    .bind "collapse" .infer (.isTag (read "rule") (.rule .collapse)) <|
    .casesOf (.two .pair (row (read "a") (read "xi")) (row (read "b") (read "yi"))) arms⟩

end Blood.Compiler.Types.Program
