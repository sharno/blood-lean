import Blood.Compiler.Signature.Note.Stages

namespace Blood.Compiler.Signature.Note
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)
open Signature.Vector (Env Proc Slot slot runtime Imports Sorter actions Supply mutate
  appendOne exchange vacant exchange_boundary read_boundary)
open Prove.Source.Typed.Control (unbind thenDo forRange resume)

set_option maxRecDepth 8192

/-- Count only descendants removed by this mode. -/
def countOne : Statement (iter measured) :=
  .whenTrue (.call .subsumes (.cons (read "p")
    (.cons (.two .get (read "set") (read "j")) (.cons (read "through") .nil))))
    (.assign (slot (Γ := iter measured) (k := .size) "removed").ref
      (.two .add (read "removed") (.lit .one)))

/-- Keep the original range boundaries during the counting pass. -/
def count : Statement measured :=
  .range "j" .infer (read "pos") (read "end_cov") countOne

/-- An empty deletion uses insertion and returns early. -/
def edit : Statement measured :=
  .seq (.whenTrue (.two .eq (read "removed") (.lit .zero))
    (.seq (.act (.insertAt (slot "set") (read "pos") (read "p"))) (.leave rfl)))
    rewriteRegion

/-- The covered range terminates at the first non-descendant. -/
def inside : Code.Term searching .bool :=
  .both (.two .lt (read "end_cov") (read "n"))
    (.call .covers (.cons (read "p")
      (.cons (.two .get (read "set") (read "end_cov")) .nil)))

/-- Scan starts at the exact insertion position. -/
def scan : Statement searching :=
  .whileLoop inside (.assign (slot (Γ := searching) (k := .size) "end_cov").ref
    (.two .add (read "end_cov") (.lit .one)))

/-- Execute all three stages after the binary search misses. -/
def miss : Statement located :=
  .bind "n" .infer (.one .count (read "set")) <|
  .bind "end_cov" .infer (read (k := .size) "pos") <|
  .seq scan <|
  .bind "removed" .explicit (.lit .zero) (.seq count edit)

/-- Exact call of the checked position query. -/
def already : Code.Term located .bool :=
  .call .atPos (.cons (read "set") (.cons (read "p")
    (.cons (read "pos") (.cons (read "through") .nil))))

/-- Main incremental-update procedure. -/
def noteIn : Proc Code.request where
  visibility := .priv
  name := "sg_note_in"
  passing
    | "set" => .mutable
    | _ => .value
  body :=
    .seq (.whenTrue (.two .eq (.one .count (read "set")) (.lit .zero))
      (.seq (.act (.push (slot "set") (.clone (read "p")))) (.leave rfl))) <|
    .bind "pos" .infer (.call .lower (.cons (read "set") (.cons (read "p") .nil))) <|
    .leaveIf rfl already miss

/-- Read and change sets select different subsumption modes. -/
def wrapper (m : Mode) : Proc Code.query where
  visibility := .priv
  name := match m with
    | .plain => "sg_note"
    | .through => "sg_note_change"
  passing
    | "set" => .mutable
    | _ => .value
  body := .act (.note (slot "set") (read "p") (Code.throughFlag m))

end Blood.Compiler.Signature.Note
