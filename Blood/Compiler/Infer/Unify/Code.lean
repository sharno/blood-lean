import Blood.Compiler.Infer.Unify.Actions

namespace Blood.Compiler.Infer.Unify.Source
open Prove.Source.Typed.Control (Fallible Passing)

/-- Parameter order of the public unifier. -/
abbrev args : Scope := [("inf", .state), ("types", .types), ("sigs", .sigs),
  ("left", .ty), ("right", .ty), ("rel", .rel)]

/-- The pair set and the mark go out of scope together. -/
abbrev locals : Scope := [("mark", .mark), ("seen", .memo)] ++ args

/-- A comparison can report only UnifyErr. -/
abbrev Block := Fallible actions .error

/-- The solver's original error is propagated after rollback. The
normal path closes the mark and never executes the deferred action. -/
def guarded : Block locals none :=
  .errdefer (.rollback dest (read "mark")) <|
  .seq (.propagate .reason (.go dest (read "types") (read "sigs") seen
    (read "left") (read "right") (read "rel"))) (.act (.close dest))

/-- Identical IDs are accepted before opening a transaction. -/
def code : Block args none :=
  .leaveIf (.two .same (read "left") (read "right")) <|
  .bind "seen" .infer (.value (.call .fresh .nil)) <|
  .bind "mark" .infer (.act (.mark dest)) guarded

/-- The comparison cache is local to this entry point. -/
def passing (name : String) : Passing :=
  if name = "inf" then .mutable else .value

end Blood.Compiler.Infer.Unify.Source
