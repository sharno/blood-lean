import Blood.Compiler.Types.Program.Helpers

namespace Blood.Compiler.Types.Program

/-- Disjunctions in `match` are left-associated, with the same bindings
in every alternative. -/
def alternatives {Δ} (first : Node Δ) (others : List (Node Δ)) : Node Δ :=
  others.foldl Node.alt first

/-- Match by constructor without binding fields. -/
def tags (t : Tag) (rest : List Tag) : Node [] := alternatives (.test t) (rest.map Node.test)

/-- No child, even though a variant can have a slot and an inference
variable has a payload. -/
def terminal : Node [] :=
  tags .unit [.never, .bool, .int, .float, .text, .param, .variant, .infer]

/-- Each alternative binds the same element ID. SIMD calls it `lane`. -/
def oneChild : Node [("elem", .tid)] :=
  alternatives (.elem .array "elem")
    ([Element.slice, .buf, .view, .mut, .simd].map fun t => .elem t "elem")

/-- Callable argument or result, as an optional ID. -/
def sigChild {Γ : Scope} (ps : Term Γ .params) (ret : Term Γ .tid) (i : Term Γ .size) :
    Term Γ .optional :=
  .choose (.two .lt i (.one .paramCount ps))
    (.one .present (.one .ty (.two .paramAt ps i)))
    (.choose (.two .eqSize i (.one .paramCount ps)) (.one .present ret) (.lit .missing))

/-- Individual child access in signature order. -/
def child : Query childArgs .optional :=
  ⟨.pub, Call.child.name, .value <| .casesOf (read "n") <|
    .cons (.node (.alt (.args "args" .done) (.items "args")))
      (.choose (.two .lt (read "i") (.one .count (read "args")))
        (.one .present (.two .atId (read "args") (read "i"))) (.lit .missing)) <|
    .cons (.node oneChild)
      (.choose (.two .eqSize (read "i") (.lit .zero))
        (.one .present (read "elem")) (.lit .missing)) <|
    .cons (.node (.alt (.signature .fn .done) (.signature .closure .done)))
      (sigChild (read "params") (read "ret") (read "i")) <|
    .cons (.node terminal) (.lit .missing) .nil⟩

/-- Each type's directly stored children, excluding borrows and nominals. -/
def stored : Query nodeArgs .ids :=
  ⟨.pub, "ty_stored", .value <| .casesOf (read "n") <|
    .cons (.node (tags .tuple [.array, .buf, .simd]))
      (.call .children (.cons (read "n") .nil)) <|
    .cons (.node (tags .named [.slice, .view, .mut, .fn, .closure, .unit, .never, .bool,
      .int, .float, .text, .param, .variant, .infer])) (.lit .empty) .nil⟩

end Blood.Compiler.Types.Program
