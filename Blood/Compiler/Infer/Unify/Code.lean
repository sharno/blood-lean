import Blood.Compiler.Infer.Unify.Actions

namespace Blood.Compiler.Infer.Unify.Source
open Prove.Source.Typed.Control (Fallible Handlers Passing)

/-- Parameter order of the public unifier. -/
abbrev args : Scope := [("inf", .state), ("types", .types), ("sigs", .sigs),
  ("left", .ty), ("right", .ty), ("rel", .rel)]

/-- The pair set and the mark go out of scope together. -/
abbrev locals : Scope := [("mark", .mark), ("seen", .memo)] ++ args

/-- A comparison can report only UnifyErr. -/
abbrev Block := Fallible actions .error

/-- The two pair-shaped errors have the same restore-and-rethrow body. -/
def restorePair (k : Difference) : Block ([("l", .ty), ("r", .ty)] ++ locals) none :=
  .seq (.act (.rollback dest (read "mark"))) <|
    .raise (.call (.diff k) (.cons (read "l") (.cons (read "r") .nil)))

/-- Each handler reconstructs the diagnostic from its own pattern bindings. -/
def handlers : Handlers actions .error locals none :=
  .cons (.diff .type) (restorePair .type) <|
  .cons (.diff .view) (restorePair .view) <|
  .cons .cycle (.seq (.act (.rollback dest (read "mark"))) <|
    .raise (.call .cycle (.cons (read "var") (.cons (read "ty") .nil)))) .nil

/-- Failure propagates to the catch block inside the current scope.
Only a normal result can reach the final close. -/
def guarded : Block locals none :=
  .seq (.handle (.propagate .reason (.go dest (read "types") (read "sigs") seen
    (read "left") (read "right") (read "rel"))) handlers) (.act (.close dest))

/-- Identical IDs are accepted before opening a transaction. -/
def code : Block args none :=
  .leaveIf (.two .same (read "left") (read "right")) <|
  .bind "seen" .infer (.value (.call .fresh .nil)) <|
  .bind "mark" .infer (.act (.mark dest)) guarded

/-- The comparison cache is local to this entry point. -/
def passing (name : String) : Passing :=
  if name = "inf" then .mutable else .value

end Blood.Compiler.Infer.Unify.Source
