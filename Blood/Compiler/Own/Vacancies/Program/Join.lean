import Blood.Compiler.Own.Vacancies.Program.Refill

namespace Blood.Compiler.Own.Vacancies.Program

set_option maxRecDepth 8192

/-- After binding the change flag. -/
abbrev changedArgs : Scope := ("changed", .bool) :: joinArgs

/-- A candidate from the first predecessor. -/
abbrev initialArgs : Scope := ("sv", .row) :: changedArgs

/-- The remaining passes retain the initial length. -/
abbrev priorArgs : Scope := ("prior", .size) :: changedArgs

/-- First pass over the original prefix. -/
abbrev markArgs : Scope := ("di", .size) :: priorArgs

/-- State of the source search for one old record. -/
abbrev searchArgs : Scope := ("src_maybe", .bool) :: ("matched", .bool) :: markArgs

/-- A candidate to append from a subsequent predecessor. -/
abbrev addArgs : Scope := ("sv", .row) :: priorArgs

/-- State of the prefix search for one incoming record. -/
abbrev findArgs : Scope := ("dst_definite", .bool) :: addArgs

/-- The selected vector always comes from the latest state of the slabs. -/
def rows {Γ : Scope} (slabs : Term Γ .slabs) (block : Term Γ .size) : Term Γ .rows :=
  .two .block (.one .blocks slabs) block

/-- A borrowed closure sees the candidate from its enclosing iteration. -/
def duplicate {Γ : Scope} (xs : Term Γ .rows)
    (candidate : Term (("e", .row) :: Γ) .row) : Term Γ .bool :=
  .any "e" .rows xs (.call .same (.cons (.var .head) (.cons candidate .nil)))

/-- Both inner scans compare slots, using opposite argument directions. -/
def matchesSlot {Γ : Scope} (v other : Term Γ .row) : Term Γ .bool :=
  .call .slot (.cons v (.cons (.one .path other) (.cons (.one .indices other) .nil)))

/-- Initial copies keep the incoming maybe bit. -/
def firstStep : Body initialArgs :=
  .whenTrue (.one .neg (duplicate (rows (read "slabs") (read "block")) (read "sv"))) <|
  .seq (.act (.append (ref "slabs") (read "block") (.one .clone (read "sv")))) <|
  .assign (ref "changed") (.lit (.flag true))

/-- The special case returns from the whole function. -/
def first : Body changedArgs :=
  .seq (.each "sv" .rows (read "src") firstStep) (.exitValue rfl (read "changed"))

/-- The first matching uncertain record ends only the inner loop. -/
def searchStep : Body (("sv", .row) :: searchArgs) :=
  .whenTrue (matchesSlot (read "sv")
    (.two .witness (rows (read "slabs") (read "block")) (read "di"))) <|
  .seq (.assign (ref "matched") (.lit (.flag true))) <|
  .whenTrue (.one .maybe (read "sv"))
    (.seq (.assign (ref "src_maybe") (.lit (.flag true))) .stop)

/-- The old row changes precisely for a missing or uncertain incoming slot. -/
def search : Body searchArgs :=
  .seq (.each "sv" .rows (read "src") searchStep) <|
  .whenTrue (.either (.one .neg (read "matched")) (read "src_maybe")) <|
  .seq (.act (.mark (ref "slabs") (read "block") (read "di") (.lit (.flag true)))) <|
  .assign (ref "changed") (.lit (.flag true))

/-- Skip a row already marked uncertain. -/
def markStep : Body markArgs :=
  .seq (.whenTrue (.one .maybe
    (.two .witness (rows (read "slabs") (read "block")) (read "di"))) .next) <|
  .bind "matched" .infer (.lit (.flag false)) <|
  .bind "src_maybe" .infer (.lit (.flag false)) search

/-- A later maybe witness overrides any earlier definite hit. -/
def findStep : Body (("di", .size) :: findArgs) :=
  let old : Term (("di", .size) :: findArgs) .row :=
    .two .witness (rows (read "slabs") (read "block")) (read "di")
  .whenTrue (matchesSlot old (read "sv")) <|
  .seq (.whenTrue (.one .maybe old) <|
    .seq (.assign (ref "dst_definite") (.lit (.flag false))) .stop) <|
  .assign (ref "dst_definite") (.lit (.flag true))

/-- Explicit fields in the record pushed by the final pass. -/
def newRow : Term findArgs .row :=
  let sv : Term findArgs .row := read "sv"
  .call .make <| .cons (.one .path sv) <| .cons (.one .loan sv) <| .cons (.one .op sv) <|
    .cons (.one .copy (.one .indices sv)) <|
    .cons (.either (.one .maybe sv) (.one .neg (read "dst_definite"))) .nil

/-- The lookup range excludes new records appended in this pass. -/
def find : Body findArgs :=
  .seq (.whenTrue (.one .neg (.one .maybe (read "sv")))
    (.range "di" .infer (.lit .zero) (read "prior") findStep)) <|
  .seq (.act (.append (ref "slabs") (read "block") newRow)) <|
  .assign (ref "changed") (.lit (.flag true))

/-- Duplicate detection includes records appended during this pass. -/
def addStep : Body addArgs :=
  .seq (.whenTrue (duplicate (rows (read "slabs") (read "block")) (read "sv")) .next) <|
  .bind "dst_definite" .infer (.lit (.flag false)) find

/-- The noninitial case retains the prefix length across both loops. -/
def passes : Body priorArgs :=
  .seq (.range "di" .infer (.lit .zero) (read "prior") markStep) <|
  .seq (.each "sv" .rows (read "src") addStep) <|
  .result rfl (read "changed")

/-- Complete parameter list, return and body of flow_join_vacancies. -/
def join : Query joinArgs .bool where
  visibility := .priv
  name := "flow_join_vacancies"
  passing := fun n => if n = "slabs" then .mutable else .value
  body :=
    .bind "changed" .infer (.lit (.flag false)) <|
    .seq (.whenTrue (read "first") first) <|
    .bind "prior" .infer (.one .count (rows (read "slabs") (read "block"))) passes

end Blood.Compiler.Own.Vacancies.Program
