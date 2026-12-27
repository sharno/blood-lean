import Blood.Compiler.Own.Flow.Program.Meaning

namespace Blood.Compiler.Own.Flow.Program
open Overlap (Key)
open Raw (State)
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Routine Output Outcome)
open Surface (Expr)

/-- Declare a typed value function with its exact name. -/
def procedure {Γ : Scope} {k : Kind} (fn : Call Γ k) (body : Body Γ k) : Query Γ k :=
  { visibility := .priv, name := fn.name, body := body }

/-- Delegate root decoding to the checked constructor's lookup. -/
def root : Query [("d", .domains), ("root", .raw .root)] (.raw .optional) :=
  procedure .root (.result rfl (.call .rootOpt
    (.cons (.one .tree (read "d")) (.cons (read "root") .nil))))

/-- The same edge expression in the standalone query and all walks. -/
def childExpr {Γ : Scope} (d : Term Γ .domains) (up : Term Γ (.raw .pathId))
    (step : Term Γ (.raw .step)) : Term Γ (.raw .optional) :=
  .two .lookup (.one .children (.one .tree d)) (.two (.raw .pair) up step)

/-- Single-step lookup. -/
def child : Query [("d", .domains), ("up", .raw .pathId), ("step", .raw .step)]
    (.raw .optional) where
  visibility := .priv
  name := "flow_child"
  body := .result rfl (childExpr (read "d") (read "up") (read "step"))

/-- The current path and the range variable are local bindings. -/
abbrev stepScope (tail : Scope) : Scope :=
  ("i", .raw .size) :: ("cur", .raw .pathId) :: (extendArgs ++ tail)

/-- Failure to find a child returns the typed None immediately. -/
def advance {tail : Scope} : Body (stepScope tail) (.raw .optional) :=
  .assignOrReturn rfl (ref "cur") .path
    (childExpr (read "d") (read "cur") (.two .step (read "steps") (read "i")))
    (.lit (.raw .absent))

/-- The two exact walks differ only in the range's lower bound. -/
def walk {tail : Scope} (start : Term (("cur", .raw .pathId) :: (extendArgs ++ tail)) (.raw .size)) :
    Body (extendArgs ++ tail) (.raw .optional) :=
  .bind "cur" .infer (read (k := .raw .pathId) "base") <|
  .seq (.range "i" .infer start (.one (.raw .length) (read "steps")) (advance (tail := tail)))
    (.result rfl (.one (.raw .someId) (read "cur")))

/-- Use all projections. -/
def extend : Query extendArgs (.raw .optional) :=
  procedure .extend (walk (tail := []) (.lit .zero))

/-- Use the projections from start onward. -/
def extendFrom : Query suffixArgs (.raw .optional) where
  visibility := .priv
  name := "flow_extend_from"
  body := walk (tail := [("start", .raw .size)]) (read "start")

/-- Physical read of the path row. -/
def pathAt {Γ : Scope} (d : Term Γ .domains) (i : Term Γ (.raw .pathId)) :
    Term Γ (.raw .row) :=
  .two (.raw .path) (.one .paths (.one .tree d)) (.one (.raw .index) i)

/-- Binding order in the loop that collapses repeated Element steps. -/
abbrev catchScope : Scope :=
  ("i", .raw .size) :: ("at", .raw .pathId) :: suffixArgs

/-- Skip an extra Element and stop at the first missing edge. -/
def catchStep : Body catchScope .collapsed :=
  .bind "step" .infer (.two .step (read "steps") (read "i")) <|
  .seq (.whenTrue (.both (.isTag (read "step") .element)
    (.one (.raw .element) (pathAt (read "d") (read "at")))) .next) <|
  .unpack "next" rfl .path (childExpr (read "d") (read "at") (read "step"))
    (.one .prefixOnly (read "at")) <|
  .assign (ref "at") (read (k := .raw .pathId) "next")

/-- A failed edge lookup returns immediately with the current id. -/
def collapseFrom : Query suffixArgs .collapsed :=
  procedure .collapseFrom <|
    .bind "at" .infer (read (k := .raw .pathId) "base") <|
    .seq (.range "i" .infer (read "start") (.one (.raw .length) (read "steps")) catchStep)
      (.result rfl (.one .exact (read "at")))

/-- The fallback lookup projects away the completion tag. -/
def extendCatch : Query suffixArgs (.raw .pathId) where
  visibility := .priv
  name := "flow_extend_catch"
  body :=
    .matchOn (.call .collapseFrom (.cons (read "d") (.cons (read "base")
      (.cons (read "steps") (.cons (read "start") .nil)))))
      (.cons .path (.result rfl (read "p")) .nil)

end Blood.Compiler.Own.Flow.Program
