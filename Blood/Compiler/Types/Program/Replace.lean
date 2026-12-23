import Blood.Compiler.Types.Program.Child

namespace Blood.Compiler.Types.Program
open Prove.Source (Ref)

/-- Both the old head and the new child list are in scope. -/
abbrev replaceArgs : Scope := [("n", .node), ("kids", .ids)]

/-- Use each parameter's old binder and its new type. -/
def formals {Γ : Scope} (params : Ref "params" Kind.params Γ)
    (kids : Ref "kids" Kind.ids Γ) : Term Γ .params :=
  .rangeMap "i" .params (.lit .zero) (.one .paramCount (.var params))
    (.call .formal (.cons (.one .mode (.two .paramAt
      (.var (.tail (by decide) params)) (read "i")))
        (.cons (.two .atId (.var (.tail (by decide) kids)) (read "i")) .nil)))

/-- Replacement preserves all non-child fields. -/
def replace : Query replaceArgs .node :=
  ⟨.pub, "ty_with_children", .value <| .casesOf (read "n") <|
    .cons (.node .path)
      (.call .named (.cons (.one (.clone .path) (read "slot"))
        (.cons (.one (.clone .ids) (read "kids")) .nil))) <|
    .cons (.node (.test .tuple))
      (.call .tuple (.cons (.one (.clone .ids) (read "kids")) .nil)) <|
    .cons (.node .len) (.call .array (.cons (read "len")
      (.cons (.two .atId (read "kids") (.lit .zero)) .nil))) <|
    .cons (.node (.test .slice))
      (.call .slice (.cons (.two .atId (read "kids") (.lit .zero)) .nil)) <|
    .cons (.node (.test .buf))
      (.call .buf (.cons (.two .atId (read "kids") (.lit .zero)) .nil)) <|
    .cons (.node (.test .view))
      (.call .view (.cons (.two .atId (read "kids") (.lit .zero)) .nil)) <|
    .cons (.node (.test .mut))
      (.call .mut (.cons (.two .atId (read "kids") (.lit .zero)) .nil)) <|
    .cons (.node .width) (.call .simd
      (.cons (.two .atId (read "kids") (.lit .zero)) (.cons (read "width") .nil))) <|
    .cons (.node (.params "params")) (.call .fn
      (.cons (formals (ref "params") (ref "kids"))
        (.cons (.two .atId (read "kids") (.one .paramCount (read "params"))) .nil))) <|
    .cons (.node (.closure "params" "forwards_fails")) (.call .closure
      (.cons (formals (ref "params") (ref "kids"))
        (.cons (.two .atId (read "kids") (.one .paramCount (read "params")))
          (.cons (read "forwards_fails") .nil)))) <|
    .cons (.node terminal) (.one (.clone .node) (read "n")) .nil⟩

end Blood.Compiler.Types.Program
