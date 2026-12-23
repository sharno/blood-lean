import Blood.Compiler.Signature.Vector.Execute

namespace Blood.Compiler.Signature.Note
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)
open Signature.Vector (Env Proc Slot slot runtime Imports Sorter actions Supply mutate
  appendOne exchange vacant exchange_boundary read_boundary)
open Prove.Source.Typed.Control (unbind thenDo forRange resume)

/-- Statement in the argument-path vector vocabulary. -/
abbrev Statement := Signature.Vector.Cmd

set_option maxRecDepth 8192

/-- Entry after lower bound has returned pos. -/
abbrev located : Scope := ("pos", .size) :: Code.request

/-- The end_cov cursor and the fixed original length. -/
abbrev searching : Scope := ("end_cov", .size) :: ("n", .size) :: located

/-- Scope of the counting loop. -/
abbrev measured : Scope := ("removed", .size) :: searching

/-- The buffer receiving paths to keep in the covered region. -/
abbrev collected : Scope := ("kept", .paths) :: measured

/-- Scope after computing the new start of the tail. -/
abbrev shifted : Scope := ("start_tail", .size) :: collected

/-- The old path at pos is bound to an unused local. -/
abbrev replaced : Scope := ("_", .transfer) :: shifted

/-- All ranges in this routine use the same variable name. -/
abbrev iter (Γ : Scope) : Scope := ("j", .size) :: Γ

/-- Transfer between two indexed places by consuming one named temporary. -/
def carry (Γ : Scope) (source : Slot (iter Γ) .paths) (i : Code.Term (iter Γ) .size)
    (name : String) (dest : Slot ((name, .transfer) :: iter Γ) .paths)
    (target : Code.Term ((name, .transfer) :: iter Γ) .size)
    (value : Slot ((name, .transfer) :: iter Γ) .transfer) : Statement (iter Γ) :=
  .effect name .infer (.openSlot source i) <|
  .effect "_" .infer (.replace dest target (.move value)) .skip

/-- Transfer one already retained path into the hole following p. -/
def putBack : Statement (iter replaced) :=
  carry replaced (slot "kept") (read "j") "item" (slot "set")
    (.two .add (.two .add (read "pos") (.lit .one)) (read "j")) (slot "item")

/-- Move a tail item to a smaller index. -/
def moveTail : Statement (iter shifted) :=
  carry shifted (slot "set") (.two .add (read "end_cov") (read "j")) "moved"
    (slot "set") (.two .add (read "start_tail") (read "j")) (slot "moved")

/-- Write the retained entries, then remove the unused suffix. -/
def restore : Statement replaced :=
  .seq (.range "j" .infer (.lit .zero) (.one .count (read "kept")) putBack)
    (.act (.truncate (slot "set")
      (.two .sub (.two .add (read "n") (.lit .one)) (read "removed"))))

/-- Avoid the tail loop when the source and destination coincide. -/
def shiftTail : Statement shifted :=
  .whenTrue (.two .lt (read "start_tail") (read "end_cov"))
    (.range "j" .explicit (.lit .zero) (.two .sub (read "n") (read "end_cov")) moveTail)

/-- The tail must be in place before writing over pos. -/
def tailAndRestore : Statement shifted :=
  .seq shiftTail <|
  .effect "_" .infer (.replace (slot "set") (read "pos") (.clone (read "p"))) restore

/-- A retained member is replaced by the vacant record and moved directly
into the temporary vector, in input order. -/
def collectOne : Statement (iter collected) :=
  .whenTrue (.one .neg (.call .subsumes (.cons (read "p")
    (.cons (.two .get (read "set") (read "j")) (.cons (read "through") .nil)))))
    (.act (.push (slot "kept") (.take (slot "set") (read "j"))))

/-- The scan can be skipped when every element in the region was subsumed. -/
def collect : Statement collected :=
  .whenTrue (.two .lt (read "removed") (.two .sub (read "end_cov") (read "pos")))
    (.range "j" .infer (read "pos") (read "end_cov") collectOne)

/-- Final stages of the in-place update. -/
def rewriteRegion : Statement measured :=
  .bind "kept" .explicit (.lit .emptyPaths) <|
  .seq collect <|
  .bind "start_tail" .infer
    (.two .add (.two .add (read "pos") (.lit .one)) (.one .count (read "kept"))) tailAndRestore

end Blood.Compiler.Signature.Note
