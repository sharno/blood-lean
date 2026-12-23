import Blood.Compiler.Own.Flow.Program.Walk

namespace Blood.Compiler.Own.Flow.Program
open Overlap (Key)
open Raw (State)
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Routine Output Outcome)
open Surface (Expr)

/-- The disjunction of three tags in handle_is_ref. -/
def isRef : Query [("hk", .handle)] (.raw .bool) :=
  procedure .isRef (.result rfl (.isTag (read "hk") .reference))

/-- Guard the column read, defaulting to Storage on an absent row. -/
def pathHandle : Query pathArgs .handle :=
  procedure .pathHandle <|
  .bind "i" .infer (.one (.raw .index) (read "path")) <|
  .result rfl (.choose (.two (.raw .lt) (read "i") (.one .count (.one .handles (read "d"))))
    (.two .handle (.one .handles (read "d")) (read "i")) (.lit .storage))

/-- Physical parent read shared by the loop initializer and the body. -/
def parent {Γ : Scope} (d : Term Γ .domains) (i : Term Γ (.raw .pathId)) :
    Term Γ (.raw .optional) := .one .up (pathAt d i)

/-- The condition value is shadowed on each successful guard. -/
abbrev parentScope : Scope := ("at", .raw .optional) :: pathArgs

/-- Each iteration receives the unwrapped predecessor in value. -/
abbrev iteration : Scope := ("value", .raw .pathId) :: parentScope

/-- Read a path's classification, then use either the general
reference predicate or a direct test for View. -/
def accepts {Γ : Scope} (t : Test) (d : Term Γ .domains) (i : Term Γ (.raw .pathId)) :
    Term Γ (.raw .bool) :=
  let kind := Prove.Source.Typed.Term.call (L := language) .pathHandle (.cons d (.cons i .nil))
  match t with
  | .reference => .call .isRef (.cons kind .nil)
  | .view => .two .same kind (.lit .view)

/-- The matched ancestor is read before assigning the next one. -/
def visit (t : Test) : Body iteration (.raw .bool) :=
  .early rfl (accepts t (read "d") (read "value")) (.lit .yes)
    (.assign (ref "at") (parent (read "d") (read "value")))

/-- Both strict-prefix walks have the same guard and update shape. -/
def ancestors (t : Test) : Query pathArgs (.raw .bool) where
  visibility := .priv
  name := match t with
    | .reference => Call.behind.name
    | .view => "flow_behind_view"
  body :=
    .bind "at" .infer (parent (read "d") (read "path")) <|
    .seq (.whileMatch (read "at") (.present t) (visit t)) (.result rfl (.lit (.raw .no)))

/-- Apply the exact walk to the root for the given formal. -/
def locate : Query formalArgs (.raw .optional) :=
  procedure .locate <|
  .bind "local" .explicit (.one .localId (.one (.raw .wide) (read "input"))) <|
  .bindOrReturn "root" .infer rfl .path
    (.call .root (.cons (read "d") (.cons (.one .localRoot (read "local")) .nil)))
    (.lit (.raw .none)) <|
  .result rfl (.call .extend (.cons (read "d") (.cons (read "root") (.cons (read "steps") .nil))))

/-- The last path's handle matters only for a value borrow. -/
def viaTest (access : Access) : Term (("path", .raw .pathId) :: formalArgs) (.raw .bool) :=
  let above : Term (("path", .raw .pathId) :: formalArgs) (.raw .bool) :=
    .call .behind (.cons (read "d") (.cons (read "path") .nil))
  match access with
  | .value => .either (accepts .reference (read "d") (read "path")) above
  | .slot => above

/-- Missing formal paths never forward a lender. -/
def via (access : Access) : Query formalArgs (.raw .bool) :=
  procedure (.via access) <|
  .bindOrReturn "path" .infer rfl .path
    (.call .locate (.cons (read "d") (.cons (read "input") (.cons (read "steps") .nil))))
    (.lit (.raw .no)) (.result rfl (viaTest access))

/-- Select the two queries in slot_addr order. -/
def held : Query heldArgs (.raw .bool) :=
  let test (a : Access) : Term heldArgs (.raw .bool) :=
    .call (.via a) (.cons (read "domains") (.cons (read "input") (.cons (read "steps") .nil)))
  procedure .held (.result rfl (.choose (read "slot_addr") (test .slot) (test .value)))

/-- Parameter order of sg_param_source. -/
abbrev sourceArgs : Scope := [("domains", .domains), ("kind", .loan), ("input", .raw .word),
  ("steps", .raw .steps), ("slot_addr", .raw .bool)]

/-- Only a view can forward the argument's existing reference. -/
def origin : Query sourceArgs .origin where
  visibility := .priv
  name := "sg_param_source"
  body :=
    .bind "held" .infer (.both (.isTag (read "kind") .view)
      (.call .held (.cons (read "domains") (.cons (read "input")
        (.cons (read "steps") (.cons (read "slot_addr") .nil)))))) <|
    .result rfl (.choose (read "held")
      (.two (.make .held) (read "input") (.one .clone (read "steps")))
      (.two (.make .storage) (read "input") (.one .clone (read "steps"))))

end Blood.Compiler.Own.Flow.Program
