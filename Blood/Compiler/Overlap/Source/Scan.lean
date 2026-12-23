import Blood.Compiler.Overlap.Source.Project

namespace Blood.Compiler.Overlap.Source
open Blood.Prove.Source (Environment Ref resolve)
open Blood.Prove.Source.Typed (Language Meaning Annotation Iteration iterate)

/-- The three scans use the exact same range bound. -/
def limit (c : Chain) : Term (pair (.slice c)) .size :=
  let left : Term (pair (.slice c)) .size := .one (.length (c := c)) (read "a")
  let right : Term (pair (.slice c)) .size := .one (.length (c := c)) (read "b")
  .choose (.two .less left right) left right

/-- Names visible during a range iteration. -/
abbrev inside (c : Chain) : Scope :=
  ("k", .size) :: ("n", .size) :: pair (.slice c)

/-- Names visible just after the loop. -/
abbrev outer (c : Chain) : Scope := ("n", .size) :: pair (.slice c)

/-- The body reads the steps again in the disjointness test, but only
on a mismatch. -/
def referenceVisit : Prove.Source.Typed.Block language .verdict (inside .keys) .iteration :=
  let a : Term (inside .keys) key := .two .get (read "a") (read "k")
  let b : Term (inside .keys) key := .two .get (read "b") (read "k")
  .skipWhen (.two .equal a b) <|
  .early (.two .split a b) (.lit (.result .disjoint)) <|
  .leave (.lit (.result .unknown))

/-- The result on falling through the complete scan. -/
def referenceEnd : Term (outer .keys) .verdict :=
  .choose (.two .lengths
    (.one (.length (c := .keys)) (read "a")) (.one (.length (c := .keys)) (read "b")))
    (.lit (.result .equal)) (.lit (.result .proper))

/-- The complete reference routine. -/
def reference : Routine (pair (.slice .keys)) .verdict :=
  ⟨.pub, "steps_overlap", .bind "n" .infer (limit .keys) <|
    .range "k" .infer (.lit .zero) (read "n") referenceVisit (.value referenceEnd)⟩

/-- The wrapper uses the returned tag. -/
def referenceAlias : Routine (pair (.slice .keys)) .bool :=
  ⟨.pub, "steps_alias", .value <| .one .invert <|
    .isTag (.two .compare (read "a") (read "b")) (.outcome .disjoint)⟩

/-- Both projected scans keep their own two lexical bindings. -/
def rawVisit (s : Side) : Prove.Source.Typed.Block language .bool (inside (.raw s)) .iteration :=
  .bind "sa" .infer
    (.one (.project (s := s)) (.two .get (read "a") (read "k"))) <|
  .bind "sb" .infer
    (.one (.project (s := s)) (.two .get (read "b") (read "k"))) <|
  .skipWhen (.two .equal (read "sa") (read "sb")) <|
  .leave (.one .invert (.two .split (read "sa") (read "sb")))

/-- The two source functions have identical syntax except for their
types and the named unary projection. -/
def scan (s : Side) : Routine (pair (.slice (.raw s))) .bool :=
  let name := match s with
    | .cfg => "cfg_steps_alias"
    | .bir => "bir_steps_alias"
  ⟨.pub, name, .bind "n" .infer (limit (.raw s)) <|
    .range "k" .infer (.lit .zero) (read "n") (rawVisit s)
      (.value (.lit (.truth true)))⟩

/-- Check the roots before borrowing the projection vectors. -/
def places (s : Side) : Routine (pair (.place s)) .bool :=
  let name := match s with
    | .cfg => "cfg_places_alias"
    | .bir => "bir_places_alias"
  let a : Term (pair (.place s)) (.place s) := read "a"
  let b : Term (pair (.place s)) (.place s) := read "b"
  ⟨.pub, name, .value <| .both (.two .roots (.one .root a) (.one .root b))
    (.two .alias (.one .view (.one .steps a)) (.one .view (.one .steps b)))⟩

end Blood.Compiler.Overlap.Source
