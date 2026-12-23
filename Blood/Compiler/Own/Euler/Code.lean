import Blood.Compiler.Own.Euler.Eval

namespace Blood.Compiler.Own.Euler
open Prove.Source (Ref resolve Environment)
open Prove.Source.Typed (Language Meaning Mutable Effects Flow Result Cmd)
open Surface (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- The compiler procedure takes just one mutable argument. -/
abbrev args : language.Scope := [("tree", .tree)]

/-- Locals that persist from one root to the next. -/
abbrev stacks : language.Scope :=
  ("stack_next", .vec .size) :: ("stack_id", .vec .pathId) :: ("clock", .clock) :: args

/-- The root and its index stay in scope throughout the while loop. -/
abbrev inside : language.Scope := ("ri", .size) :: ("r", .pathId) :: stacks

/-- Common locals on both sides of the child-index test. -/
abbrev current : language.Scope :=
  ("idx", .size) :: ("ci", .size) :: ("cur", .pathId) :: ("top", .size) :: inside

/-- tree.child_lists[ci] -/
def children : Term current (.vec .pathId) :=
  .two .get (.one .children (read "tree")) (read "ci")

/-- Read the child, advance the parent cursor, timestamp the child and
push its id and an independent zero cursor. -/
def descend : Command current :=
  .bind "child" .infer (.two .get children (read "idx")) <|
  .seq (.store .cursor (dest "stack_next") (read "top") (.two .add (read "idx") (.lit .one))) <|
  .bind "chi" .infer (.one .ordinal (read "child")) <|
  .seq (.store .enter (dest "tree") (read "chi") (read "clock")) <|
  .seq (.assign (dest "clock") (.two .tick (read "clock") (.lit .initial))) <|
  .seq (.push (k := .pathId) (dest "stack_id") (read "child")) <|
  .push (k := .size) (dest "stack_next") (.lit .zero)

/-- An empty pop would break the loop here. -/
def ascend : Command current :=
  .seq (.store .leave (dest "tree") (read "ci") (read "clock")) <|
  .seq (.assign (dest "clock") (.two .tick (read "clock") (.lit .initial))) <|
  .seq (.pop (k := .pathId) (dest "stack_id")) <|
  .pop (k := .size) (dest "stack_next")

/-- One execution of the whole body of the while loop. -/
def step : Command inside :=
  .bind "top" .infer
    (.two .sub (.one (.len (k := .pathId)) (read "stack_id")) (.lit .one)) <|
  .bind "cur" .infer (.two (.get (k := .pathId)) (read "stack_id") (read "top")) <|
  .bind "ci" .infer (.one .ordinal (read "cur")) <|
  .bind "idx" .infer (.two (.get (k := .size)) (read "stack_next") (read "top")) <|
  .branch (.two .lt (read "idx") (.one .len children)) descend ascend

/-- Test the id stack, without consulting the cursor stack. -/
def more : Term inside .bool :=
  .two .gt (.one (.len (k := .pathId)) (read "stack_id")) (.lit .zero)

/-- One iteration of the outer loop. -/
def root : Command (("r", .pathId) :: stacks) :=
  .bind "ri" .infer (.one .ordinal (read "r")) <|
  .seq (.store .enter (dest "tree") (read "ri") (read "clock")) <|
  .seq (.assign (dest "clock") (.two .tick (read "clock") (.lit .initial))) <|
  .seq (.push (k := .pathId) (dest "stack_id") (read "r")) <|
  .seq (.push (k := .size) (dest "stack_next") (.lit .zero)) <|
  .whileLoop more step

/-- The entire declaration in the typed command interpreter. -/
def program : Prove.Source.Typed.Procedure effects args :=
  ⟨.priv, "own_path_finish_euler",
    .bind "clock" .explicit (.lit .initial) <|
    .bind "stack_id" .explicit (.lit (.empty (k := .pathId))) <|
    .bind "stack_next" .explicit (.lit (.empty (k := .size))) <|
    .forEach (k := .pathId) "r" (.one .roots (read "tree")) root⟩

end Blood.Compiler.Own.Euler
