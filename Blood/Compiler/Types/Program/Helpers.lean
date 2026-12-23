import Blood.Compiler.Types.Program.Meaning

namespace Blood.Compiler.Types.Program

/-- The checker treats an exclusive or consuming formal as a write. -/
def fromBinder : Query [("b", .binder .checker)] .rel :=
  ⟨.pub, "Rel.from_binder", .value <| .casesOf (read "b") <|
    .cons (.binder .checker .view) (.lit (.rel .read)) <|
    .cons .writable (.lit (.rel .write)) .nil⟩

/-- Convert the checker context to a comparison policy. -/
def viewRule : Query [("r", .rel)] (.rule .checker) :=
  ⟨.pub, "Rel.view_rule", .value <| .casesOf (read "r") <|
    .cons (.rel .read) (.lit (.rule .checker .collapse)) <|
    .cons (.rel .write) (.lit (.rule .checker .distinct)) <|
    .cons (.rel .exact) (.lit (.rule .checker .exact)) .nil⟩

/-- BIR has separate load, in-out and transfer conventions. -/
def convention : Query [("b", .binder .ir)] .convention :=
  ⟨.pub, "binder_convention", .value <| .casesOf (read "b") <|
    .cons (.binder .ir .view) (.lit (.convention .read)) <|
    .cons (.binder .ir .mut) (.lit (.convention .inout)) <|
    .cons (.binder .ir .move) (.lit (.convention .move)) .nil⟩

/-- The Ordinal constructor is applied to a widened u32 constant. -/
def absent : Query [] .tid :=
  ⟨.priv, Call.absent.name, .value (.one .ofSize (.one .wide (.lit .max)))⟩

/-- The seven leaf cases in the upstream disjunction. -/
def leaf : Query nodeArgs .bool :=
  let isOne := fun t => (show Term nodeArgs .bool from .isTag (read "n") (.node (.test t)))
  ⟨.priv, Call.leaf.name, .value <|
    .either (.either (.either (.either (.either (.either (isOne .unit) (isOne .never))
      (isOne .bool)) (isOne .int)) (isOne .float)) (isOne .text)) (isOne .param)⟩

/-- Per-index data under the first-mismatch search. -/
abbrev binderScope : Scope := ("i", .size) :: binderArgs

/-- Retrieve a binder by indexing its parameter vector. -/
def mode (ps : Term binderScope .params) : Term binderScope (.binder .ir) :=
  .one .mode (.two .paramAt ps (read "i"))

/-- A mismatching length preempts every parameter access. -/
def binders : Query binderArgs .bool :=
  let n : Term binderArgs .size := .one .paramCount (read "ps")
  let m : Term binderArgs .size := .one .paramCount (read "qs")
  ⟨.priv, Call.binders.name, .value <|
    .choose (.two .neq n m) (.lit (.bool false))
      (.first "i" (.lit .zero) n
        (.one .neg (.two .eqBinder (mode (read "ps")) (mode (read "qs"))))
        (.lit (.bool false)) (.lit (.bool true)))⟩

/-- Table access expression before the final index. -/
def nodes {Γ : Scope} (t : Term Γ .table) : Term Γ .nodes := .one .nodes t

/-- The same out-of-range guard is used by the child and step routines. -/
def beyond {Γ : Scope} (t : Term Γ .table) (idx : Term Γ .size) : Term Γ .bool :=
  .two .ge idx (.one .nodeCount (nodes t))

/-- A type-table row is read only after the guard. -/
def row {Γ : Scope} (t : Term Γ .table) (idx : Term Γ .size) : Term Γ .node :=
  .two .nodeAt (nodes t) idx

/-- Parent and child ordinals for the indexed comparison accessor. -/
abbrev queryArgs : Scope := [("t", .table), ("id", .tid), ("i", .size)]

/-- Access the numbered element of a vector, falling back beyond the end. -/
def element {Γ : Scope} (xs : Term Γ .ids) (idx : Term Γ .size) : Term Γ .tid :=
  .choose (.two .lt idx (.one .count xs)) (.two .atId xs idx) (.call .absent .nil)

/-- Parameter type first, result if exactly at the length, then sentinel. -/
def sigElem {Γ : Scope} (ps : Term Γ .params) (ret : Term Γ .tid) (idx : Term Γ .size) :
    Term Γ .tid :=
  .choose (.two .lt idx (.one .paramCount ps)) (.one .ty (.two .paramAt ps idx))
    (.choose (.two .eqSize idx (.one .paramCount ps)) ret (.call .absent .nil))

/-- `ty_kid` includes exactly the indexed cases of a comparison. -/
def kid : Query queryArgs .tid :=
  ⟨.pub, "ty_kid", .bind "at" .infer (.one .index (read "id")) <|
    .early (beyond (read "t") (read "at")) (.call .absent .nil) <|
    .value <| .casesOf (row (read "t") (read "at")) <|
    .cons (.node (.items "items")) (element (read "items") (read "i")) <|
    .cons (.node (.args "args" .rest)) (element (read "args") (read "i")) <|
    .cons (.node (.alt (.signature .fn .done) (.signature .closure .rest)))
      (sigElem (read "params") (read "ret") (read "i")) <|
    .cons (.node .any) (.call .absent .nil) .nil⟩

end Blood.Compiler.Types.Program
