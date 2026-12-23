import Blood.Compiler.Own.Vacancies.Program.Meaning

namespace Blood.Compiler.Own.Vacancies.Program
open Prove.Source.Typed.Control (Stmt)

set_option maxRecDepth 8192

/-- Compare all four key fields in source order. -/
def same : Query sameArgs .bool where
  visibility := .priv
  name := "flow_vacancy_same"
  body := .result rfl <|
    .both (.both (.both
      (.two (.eq .path) (.one .path (read "a")) (.one .path (read "b")))
      (.two (.eq .loan) (.one .loan (read "a")) (.one .loan (read "b"))))
      (.two (.eq .op) (.one .op (read "a")) (.one .op (read "b"))))
      (.two (.eq .values) (.one .indices (read "a")) (.one .indices (read "b")))

/-- A refill ignores the loan and operation fields. -/
def slot : Query slotArgs .bool where
  visibility := .priv
  name := "flow_vacancy_slot"
  body := .result rfl <| .both
    (.two (.eq .path) (.one .path (read "v")) (read "path"))
    (.two (.eq .values) (.one .indices (read "v")) (read "at"))

/-- The mapping lookup is a separate function, with its own failure case. -/
def path : Query pathArgs .path where
  visibility := .priv
  name := "flow_path"
  body := .result rfl <|
    .two .path (.one .mapping (read "d"))
      (.one .pathIndex (.one .cfgPath
        (.two .place (.one .places (read "g")) (.one .placeIndex (read "p")))))

/-- Scope of the projected indices. -/
abbrev outArgs : Scope := ("out", .values) :: indicesArgs

/-- A match binds the temporary before reading from the ValId column. -/
def indexStep : Stmt actions (some .values) (("step", .step) :: outArgs) :=
  .whenLet (read "step") .element <|
    .act (.pushValue (ref "out") (.two .index (.one .temps (read "m"))
      (.one .tempIndex (read "at"))))

/-- Iterate in place order, including every repeated index. -/
def indices : Query indicesArgs .values where
  visibility := .priv
  name := "flow_indices"
  body :=
    .bind "out" .explicit (.lit .values) <|
    .seq (.each "step" .steps
      (.one .steps (.two .viewPlace (read "g") (read "place"))) indexStep) <|
    .result rfl (read "out")

/-- The flags have different initial values and independent update rules. -/
abbrev keepArgs : Scope :=
  [("keep", .rows), ("definite", .bool), ("closed", .bool), ("path", .path),
    ("at", .values)] ++ refillArgs

/-- Remove every matched record, even if one was only possible. -/
def refillStep : Body (("v", .row) :: keepArgs) :=
  .branch (.both (.two .gt (.one .length (read "at")) (.lit .zero))
    (.call .slot (.cons (read "v") (.cons (read "path") (.cons (read "at") .nil)))))
    (.seq (.assign (ref "closed") (.lit (.flag true)))
      (.whenTrue (.one .maybe (read "v")) (.assign (ref "definite") (.lit (.flag false)))))
    (.act (.pushRow (ref "keep") (.one .clone (read "v"))))

/-- Assignment to the cursor occurs after the scan. -/
def refillEnd : Body keepArgs :=
  .seq (.each "v" .rows (.one .current (read "cur")) refillStep) <|
  .seq (.act (.replace (ref "cur") (read "keep"))) <|
  .result rfl (.both (read "closed") (read "definite"))

/-- The zero-length branch skips both the value and path lookups. -/
def refill : Query refillArgs .bool where
  visibility := .priv
  name := "flow_refill"
  passing := fun name => if name = "cur" then .mutable else .value
  body :=
    .early rfl (.two (.eq .size) (.one .count (.one .current (read "cur"))) (.lit .zero))
      (.lit (.flag false)) <|
    .bind "at" .infer (.call .indices
      (.cons (read "g") (.cons (read "m") (.cons (read "dst") .nil)))) <|
    .bind "path" .infer (.call .path
      (.cons (read "g") (.cons (read "d") (.cons (read "dst") .nil)))) <|
    .bind "closed" .infer (.lit (.flag false)) <|
    .bind "definite" .infer (.lit (.flag true)) <|
    .bind "keep" .explicit (.lit .rows) refillEnd

end Blood.Compiler.Own.Vacancies.Program
