import Blood.Compiler.Infer.Trail.Actions

namespace Blood.Compiler.Infer.Program
open Prove.Source.Typed.Control (Routine Stmt)

/-- Only the inference table is changed. -/
abbrev infArgs : Scope := [("inf", .table)]
/-- One physical index and its next state. -/
abbrev setArgs : Scope := [("inf", .table), ("index", .size), ("next", .slot)]
/-- The rollback handle is passed by value. -/
abbrev rollbackArgs : Scope := [("inf", .table), ("mark", .mark)]
/-- The two lexical bindings in the undo loop. -/
abbrev loopArgs : Scope := [("e", .undo), ("last", .size)] ++ rollbackArgs

/-- The constructor uses default initializers only. -/
def create : Routine actions [] (some .table) where
  visibility := .pub
  name := "InferTable.new"
  body := .result rfl (.call .table .nil)

/-- Read the physical vector length. -/
def length {Γ : Scope} {k : Kind} (c : Column k) (ref : Dest Γ) : Term Γ .size :=
  .one .len (.one (.column c) (.var ref))

/-- One mark and one return of exactly the same undo length. -/
def mark : Routine actions infArgs (some .mark) where
  visibility := .pub
  name := "InferTable.mark"
  passing := fun _ => .mutable
  body :=
    .seq (.act (.push dest .marks (length .undo dest))) <|
    .result rfl (.call .mark (.cons (length .undo dest) .nil))

/-- The original slot and rank are both read before either is changed. -/
def saved : Term setArgs .undo :=
  .call .undo <| .cons (read "index") <|
    .cons (.two .get (.one (.column .slots) (read "inf")) (read "index")) <|
    .cons (.two .get (.one (.column .ranks) (read "inf")) (read "index")) .nil

/-- Write with conditional trailing. -/
def setSlot : Routine actions setArgs none where
  visibility := .priv
  name := "infer_set_slot"
  passing := fun name => if name = "inf" then .mutable else .value
  body :=
    .seq (.whenTrue (.two .ne (length .marks dest) (.lit .zero)) (.act (.push dest .undo saved))) <|
    .act (.set dest .slots (read "index") (read "next"))

/-- The second conditional reads the length after the first truncation. -/
def close : Routine actions infArgs none where
  visibility := .priv
  name := "infer_close_mark"
  passing := fun _ => .mutable
  body :=
    .seq (.whenTrue (.two .ne (length .marks dest) (.lit .zero))
      (.act (.cut dest .marks (.two .sub (length .marks dest) (.lit .one))))) <|
    .whenTrue (.two .eq (length .marks dest) (.lit .zero))
      (.act (.cut dest .undo (.lit .zero)))

/-- Remove the saved entry from the buffer, then restore slot and rank. -/
def restore : Stmt actions none loopArgs :=
  .seq (.act (.cut dest .undo (read "last"))) <|
  .seq (.act (.set dest .slots (.one .index (read "e")) (.one .slot (read "e")))) <|
  .act (.set dest .ranks (.one .index (read "e")) (.one .rank (read "e")))

/-- One visit of the while body. -/
def undoStep : Stmt actions none rollbackArgs :=
  .bind "last" .infer (.two .sub (length .undo dest) (.lit .one)) <|
  .bind "e" .infer (.two .get (.one (.column .undo) (read "inf")) (read "last")) restore

/-- Continue as long as there is a saved write after this mark. -/
def more : Term rollbackArgs .bool :=
  .two .gt (length .undo dest) (.one .trail (read "mark"))

/-- After all reversals close exactly one level. -/
def rollback : Routine actions rollbackArgs none where
  visibility := .pub
  name := "InferTable.rollback"
  passing := fun name => if name = "inf" then .mutable else .value
  body := .seq (.whileLoop more undoStep) (.act (.close dest))

end Blood.Compiler.Infer.Program
