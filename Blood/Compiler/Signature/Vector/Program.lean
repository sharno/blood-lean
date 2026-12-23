import Blood.Compiler.Signature.Vector.Meaning

namespace Blood.Compiler.Signature.Vector
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)

set_option maxRecDepth 8192

/-- The ordinary and storage loops use different second parameters. -/
inductive Form where
  /-- Select a subsumption mode at run time. -/
  | paths
  /-- Keep strict descendants in a second vector. -/
  | storage

/-- The second parameter determines both the type and passing mode. -/
def extra : Form → String × Kind
  | .paths => ("through", .bool)
  | .storage => ("held", .paths)

/-- Parameter environment and nested local scopes of the two loops. -/
abbrev params (f : Form) : Scope := [("set", .paths), extra f]

/-- State immediately after saving the initial length. -/
abbrev counted (f : Form) : Scope := ("n", .size) :: params f

/-- Local stack and write cursor. -/
abbrev cursors (f : Form) : Scope :=
  ("w", .size) :: ("stack", .indices) :: counted f

/-- Body of the range iteration, including its read cursor. -/
abbrev current (f : Form) : Scope := ("r", .size) :: cursors f

variable {f : Form}

/-- The indexed path being considered. -/
def item : Code.Term (current f) .path := .two .get (read "set") (read "r")

/-- The path at the top stack index. -/
def top : Code.Term (current f) .path :=
  .two .get (read "set") (.two .index (read "stack")
    (Code.pred (.one .height (read "stack"))))

/-- Check the stack before the indexed read. -/
def nonempty : Code.Term (current f) .bool :=
  .two .gt (.one .height (read "stack")) (.lit .zero)

/-- The pop loop consults prefix coverage independently of mode. -/
def testPop : Code.Term (current f) .bool :=
  .both nonempty (.one .neg (.call .covers (.cons top (.cons item .nil))))

/-- Stop on a missing entry, as required by the source. -/
def prune : Cmd (current f) :=
  .whileLoop testPop (.discardOrBreak (.pop (slot "stack")))

/-- Storage always tests ordinary prefix subsumption. -/
def flag (f : Form) : Code.Term (current f) .bool :=
  match f with
  | .paths => read "through"
  | .storage => .lit (.flag false)

/-- The candidate is redundant only when subsumed by the surviving top. -/
def covered : Code.Term (current f) .bool :=
  .both nonempty (.call .subsumes (.cons top (.cons item (.cons (flag f) .nil))))

/-- The storage variant promotes the original value, leaving a dummy
at r. The lexical moved slot is consumed by the push. -/
def promote : Cmd (current .storage) :=
  .effect "moved" .infer (.openSlot (slot "set") (read "r")) <|
  .act (.push (slot "held") (.move (slot "moved")))

/-- An exact duplicate is never promoted. -/
def discard (f : Form) : Cmd (current f) :=
  match f with
  | .paths => .next
  | .storage =>
    .seq (.whenTrue (.one .neg (.call .pathEq (.cons top (.cons item .nil)))) promote) .next

/-- Move r into w using exactly two replacements. -/
def relocate : Cmd (current f) :=
  .effect "moved" .infer (.openSlot (slot "set") (read "r")) <|
  .effect "_" .infer (.replace (slot "set") (read "w") (.move (slot "moved"))) .skip

/-- When r equals w no copy or replacement is needed. -/
def keep : Cmd (current f) :=
  .seq (.whenTrue (.two .ne (read "w") (read "r")) relocate) <|
  .seq (.act (.pushIndex (slot "stack") (read "w"))) <|
  .assign (slot (k := .size) (Γ := current f) "w").ref (.two .add (read "w") (.lit .one))

/-- Complete range body, retaining the early continue. -/
def step : Cmd (current f) :=
  .seq prune (.seq (.whenTrue covered (discard f)) keep)

/-- Erase the stack and w, then expose the retained vector and the
second argument. -/
def finish (f : Form) : Cmd (cursors f) :=
  .act (.truncate (slot "set") (read "w"))

/-- Range and final truncation under the source's local bindings. -/
def compactRange (f : Form) : Cmd (cursors f) :=
  .seq (.range "r" .explicit (.lit .zero) (read "n") step) (finish f)

/-- The two procedures have the same sort and compaction schedule. -/
def compact (f : Form) : Proc (params f) where
  visibility := .priv
  name := match f with
    | .paths => "sg_canonicalize_paths"
    | .storage => "sg_canonicalize_storage"
  passing
    | "set" | "held" => .mutable
    | _ => .value
  body :=
    .bind "n" .infer (.one .count (read "set")) <|
    .leaveIf rfl (.two .le (read "n") (.lit .one)) <|
    .seq (.act (.sort (slot "set"))) <|
    .bind "stack" .explicit (.one .reserve (read "n")) <|
    .bind "w" .explicit (.lit .zero) <|
    compactRange f

end Blood.Compiler.Signature.Vector
