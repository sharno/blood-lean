import Blood.Compiler.BIR.Stores.Meaning

namespace Blood.Compiler.BIR.Stores.Program

/-- Grouped field and element alternatives. -/
def proj : Function projArgs .word :=
  ⟨.pub, "proj_ty", .value <| .casesOf (read "hop") <|
    .cons .field (read "field_ty") <| .cons .elem (read "elem_ty") .nil⟩

/-- Index the slot or select the final hop, never both. -/
def place : Function placeArgs .word :=
  let steps : Term placeArgs .hops := .one .steps (read "place")
  let len : Term placeArgs .size := .one .length steps
  ⟨.pub, "place_ty", .value <| .choose (.two .eq len (.lit .zero))
    (.one .ty (.two .slot (.one .slots (read "f")) (.one .widen (.one .root (read "place")))))
    (.call .proj (.cons (.two .hop steps (.two .sub len (.lit .one))) .nil))⟩

/-- Missing type ids use byte zero. -/
def linear : Function kindArgs .byte :=
  let i : Term kindArgs .size := .one .widen (read "ty")
  ⟨.priv, "own_linear_kind", .value <| .choose (.two .lt i (.one .count (read "lin")))
    (.two .flag (read "lin") i) (.lit (.byte 0))⟩

/-- Reason and location are passed to the record constructor unmodified. -/
def failure : Function failArgs .error :=
  let origin : Term failArgs .origin :=
    .call .origin (.cons (read "f") (.cons (read "bi") (.cons (read "ii") .nil)))
  ⟨.priv, "own_fail", .value <| .call .make
    (.cons (read "bi") (.cons (read "ii") (.cons (read "rule") (.cons origin .nil))))⟩

/-- Common failure expression, with coordinate conversion at each call. -/
def report {Γ : Scope} (f : Term Γ .qualified) (bi ii : Term Γ .size) (r : Rule) : Check Γ :=
  .raise <| .call .fail <| .cons f <| .cons (.one .narrow bi) <| .cons (.one .narrow ii) <|
    .cons (.lit (.rule r)) .nil

/-- Reject slots past the bound before reading their types. -/
def bound : Check boundArgs :=
  .whenTrue (.two .ge (.one .widen (read "slot")) (read "ns"))
    (report (read "f") (read "bi") (read "ii") .dimensions)

/-- The place pattern is in scope from the final conjunct onwards. -/
abbrev matched : Scope := ("place", .place) :: guardArgs

/-- The final two conditionals share the same lookup result. -/
def byKind (n : UInt8) (r : Rule) : Check (("kind", .byte) :: matched) :=
  .whenTrue (.two .same (read "kind") (.lit (.byte n)))
    (report (read "f") (read "bi") (read "ii") r)

/-- The source checks the indeterminate class first. -/
def dispatch : Check (("kind", .byte) :: matched) :=
  .seq (byKind 2 .dimensions) (byKind 1 .fillOccupied)

/-- Propagate a slot error before dispatching on the final type. -/
def inspect : Check matched :=
  .seq (.attempt <| .call .bound <| .cons (read "f") <| .cons (read "bi") <|
    .cons (read "ii") <| .cons (.one .root (read "place")) <| .cons (read "ns") .nil) <|
  .bind "kind" .infer
    (.call .linear <| .cons (.one .flags (read "om")) <|
      .cons (.two .placeTy (read "f") (read "place")) .nil) <|
  dispatch

/-- Test whether any hop in the bound place is an index. -/
def hasIndex : Term matched .bool :=
  .any "step" .hops (.one .steps (read "place")) (.isTag (read "step") .index)

/-- The complete guard from the verifier's instruction loop. -/
def guardCode : Check guardArgs :=
  .whenMatch (.isTag (.two .tag (.one .tags (read "pl")) (read "k")) .projected)
    (.one .op (read "inst_cur")) .store hasIndex inspect

end Blood.Compiler.BIR.Stores.Program
