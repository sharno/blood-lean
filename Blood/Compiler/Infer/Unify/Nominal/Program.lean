import Blood.Compiler.Infer.Unify.Nominal.Language

namespace Blood.Compiler.Infer.Unify.Nominal
open Prove.Source.Typed (Function)
open Prove.Source.Typed.Control (Routine Stmt)

/-- Parameters of the count method. -/
abbrev countArgs : Scope := [("s", .env)]

/-- A shared mapping takes priority over the local vector. -/
def sigCount : Function language countArgs .size :=
  let n : Term countArgs .size := .one .mapped (read "s")
  ⟨.pub, "Sigs.sig_count", .value (.choose (.two .eq n (.lit .zero)) (.one .owned (read "s")) n)⟩

/-- Parameters of a single hop. -/
abbrev hopArgs : Scope := [("env", .env), ("row", .word), ("slot", .size)]

/-- The logical length is applicable only to an aligned vector. -/
def suppressed : Term (("r", .size) :: hopArgs) .bool :=
  let rows : Term (("r", .size) :: hopArgs) .size := .one .rows (read "env")
  let lengths : Term (("r", .size) :: hopArgs) .size := .one .lengths (read "env")
  .both (.both (.two .eq lengths rows) (.two .lt (read "r") lengths))
    (.two .ge (read "slot") (.one .widen (.two .limit (read "env") (read "r"))))

/-- The physical reads remain guarded independently of the logical bound. -/
def sigHop : Function language hopArgs .maybe :=
  let rows : Term (("r", .size) :: hopArgs) .size := .one .rows (read "env")
  let edges : Term (("r", .size) :: hopArgs) .edges := .two .row (read "env") (read "r")
  ⟨.pub, "sig_hop", .bind "r" .infer (.one .widen (read "row")) <|
    .early suppressed (.lit .missing) <|
    .value (.choose (.either (.two .ge (read "r") rows) (.two .ge (read "slot") (.one .width edges)))
      (.lit .missing) (.two .edge edges (read "slot")))⟩

/-- Parameters of a suffix traversal. -/
abbrev walkArgs : Scope := [("env", .env), ("start", .word), ("path", .path), ("skip", .size)]

/-- Updated row and immutable arguments. -/
abbrev active : Scope := ("row", .word) :: walkArgs

/-- Body of one iteration, including the two distinct early exits. -/
def step : Stmt actions (some .maybe) (("i", .size) :: active) :=
  .seq (.whenTrue (.two .ge (.one .widen (read "row")) (.one .count (read "env")))
          (.yieldValue rfl (.lit .missing))) <|
    .assignOrYield rfl (.tail (by decide) .head) .word
      (.call .hop (.cons (read "env") (.cons (read "row")
        (.cons (.one .widen (.two .component (read "path") (read "i"))) .nil))))
      (.lit .missing)

/-- The last edge can point outside the environment too. -/
def finish : Stmt actions (some .maybe) (("found", .maybe) :: active) :=
  .guarded (.after (.matchTag (read "found") .found)
    (.two .ge (.one .widen (read "value")) (.one .count (read "env"))))
    (.result rfl (.lit .missing)) (.result rfl (read "found"))

/-- Forwarded paths bypass even a zero-length traversal. -/
def sigWalk : Routine actions walkArgs (some .maybe) where
  visibility := .pub
  name := "sig_walk"
  body := .early rfl (.one .forwarded (read "path")) (.lit .missing) <|
    .bind "row" .explicit (read "start") <|
    .bindRange rfl "found" .explicit "i" .explicit (read "skip") (.one .depth (read "path"))
      step (.call .found (.cons (read "row") .nil)) finish

/-- Parameters of the public lookup. -/
abbrev lookupArgs : Scope := [("env", .env), ("path", .path)]

/-- The first component indexes the root vector, not a dependency row. -/
def lookup : Function language lookupArgs .maybe :=
  let first : Term lookupArgs .size := .one .widen (.two .component (read "path") (.lit .zero))
  ⟨.pub, "row_at", .value <|
    .choose (.either (.either (.one .forwarded (read "path"))
        (.two .eq (.one .depth (read "path")) (.lit .zero)))
        (.two .ge first (.one .slots (read "env"))))
      (.lit .missing)
      (.call .walk (.cons (read "env") (.cons (.two .root (read "env") first)
        (.cons (read "path") (.cons (.lit .one) .nil)))))⟩

end Blood.Compiler.Infer.Unify.Nominal
