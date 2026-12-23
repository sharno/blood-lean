import Blood.Compiler.Infer.Occurs.Source.Actions

namespace Blood.Compiler.Infer.Occurs.Source
open Prove.Source.Typed.Control (Routine Stmt)

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

/-- Arguments of InferTable.occurs in declaration order. -/
abbrev args : Scope := [("inf", .state), ("types", .types), ("var", .var), ("ty", .ty)]
/-- First id and ordinal, before allocating a queue. -/
abbrev initial : Scope := [("fk", .size), ("first", .ty), ("needle", .var)] ++ args
/-- Generation and body size stay fixed while scanning. -/
abbrev loopArgs : Scope := [("gen", .stamp), ("n", .size)] ++ initial
/-- The rebinding index of the outer loop. -/
abbrev cursor : Scope := ("i", Kind.size) :: loopArgs
/-- Current head and resolved ordinal. -/
abbrev atRow : Scope := [("k", .size), ("cur", .ty)] ++ cursor
/-- Child enumeration index. -/
abbrev kids : Scope := ("ci", Kind.size) :: atRow
/-- The result type of all early exits and value breaks. -/
abbrev Code := Stmt actions (some .bool)

/-- Guard of the child enumeration loop. -/
def childTest : Term kids .child :=
  .two .child (.two .get (.one .nodes (read "types")) (read "k")) (read "ci")

/-- Each iteration appends exactly one occurrence of the child. -/
def pushChild : Code (("child", .ty) :: kids) :=
  .seq (.act (.push (ref "inf") (read "child")))
    (.act (.increment (ref "ci") (.lit .one)))

/-- Enumerate until the first missing child. -/
def children : Code kids := .whileMatch childTest .present pushChild

/-- Mark before visiting children. Variable rows perform a root test
and never enter the enumeration loop. -/
def consume : Code atRow :=
  .seq (.act (.mark (ref "inf") (read "k") (read "gen"))) <|
  .branchLet (.two .get (.one .nodes (read "types")) (read "k")) (.variable "v")
    (.whenEffect (.compare (ref "inf") (read "v") (read "needle"))
      (.yieldValue rfl (.lit .yes)))
    (.bind "ci" .explicit (.lit .zero) children)

/-- The stamp array is indexed only after checking the type-table bound. -/
def fresh : Term atRow .bool :=
  .both (.two .lt (read "k") (read "n"))
    (.two .ne (.two .get (.one .seen (read "inf")) (read "k")) (read "gen"))

/-- Only a completed, nonmatching visit resumes the indexed loop. -/
def visit : Code atRow :=
  .seq (.whenTrue fresh consume) (.recur (.two .add (read "i") (.lit .one)))

/-- Re-read the dynamic queue length at the beginning of each iteration. -/
def iteration : Code cursor :=
  .seq (.whenTrue (.two .eq (read "i") (.one .length (.one .work (read "inf"))))
    (.yieldValue rfl (.lit .no))) <|
  .effect "cur" .infer (.resolve (ref "inf") (read "types")
    (.two .get (.one .work (read "inf")) (read "i"))) <|
  .bind "k" .infer (.one .index (read "cur")) visit

/-- Save the allocated generation and seed the queue. -/
def seed : Code loopArgs :=
  .seq (.act (.gen (ref "inf") (read "gen"))) <|
  .seq (.act (.truncate (ref "inf") (.lit .zero))) <|
  .seq (.act (.push (ref "inf") (read "first"))) <|
  .indexed rfl "i" .explicit (.lit .zero) iteration

/-- A wrapped generation must not leave stale entries with stamp one. -/
def reset : Code loopArgs :=
  .seq (.whenTrue (.two .same (read "gen") (.lit .clear))
    (.seq (.act (.clear (ref "inf") "item" .clear))
      (.assign (ref (k := .stamp) "gen") (.lit .start)))) seed

/-- Resize the stamp array and advance its counter. -/
def prepare : Code initial :=
  .bind "n" .infer (.one .length (.one .nodes (read "types"))) <|
  .seq (.act (.grow (ref "inf") (read "n") (.lit .clear))) <|
  .bind "gen" .infer (.two .wrap (.one .gen (read "inf")) (.lit .start)) reset

/-- Early exits consult the same type row and child accessor as the loop. -/
def dispatch : Code initial :=
  .early rfl (.two .ge (read "fk") (.one .length (.one .nodes (read "types")))) (.lit .no) <|
  .earlyEffect rfl (.two .get (.one .nodes (read "types")) (read "fk")) (.variable "fv")
    (.compare (ref "inf") (read "fv") (read "needle")) <|
  .early rfl (.isTag (.two .child (.two .get (.one .nodes (read "types")) (read "fk"))
    (.lit .zero)) .absent) (.lit .no) prepare

/-- The checked routine, including all parameters and their passing modes. -/
def occurs : Routine actions args (some .bool) where
  visibility := .pub
  name := "InferTable.occurs"
  passing := fun name => if name = "inf" then .mutable else .value
  body :=
    .effect "needle" .infer (.find (ref "inf") (read "var")) <|
    .effect "first" .infer (.resolve (ref "inf") (read "types") (read "ty")) <|
    .bind "fk" .infer (.one .index (read "first")) dispatch

end Blood.Compiler.Infer.Occurs.Source
