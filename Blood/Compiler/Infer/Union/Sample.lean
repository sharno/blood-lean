import Blood.Compiler.Infer.Union.Model

namespace Blood.Compiler.Infer

/-- The complete projected input and output of an upstream union call. -/
structure Sample where
  /-- Table immediately before the call. -/
  before : Arena
  /-- First variable argument. -/
  x : Var
  /-- Second variable argument. -/
  y : Var
  /-- A successful unit procedure carries no error. -/
  failure : Option UnifyErr
  /-- All six observed columns immediately after the call. -/
  after : Arena
deriving DecidableEq, Repr

/-- Reconstitute the compiler response without conflating it with
the separate question of whether the source interpreter ran. -/
def Sample.expected (s : Sample) : Attempt :=
  (match s.failure with | none => .ok () | some e => .error e, s.after)

/-- An observable error preserves all payloads and their order. -/
def failureOf : Except UnifyErr Unit → Option UnifyErr
  | .ok () => none
  | .error e => some e

/-- A finite executable certificate. Supplied columns must leave room
for both potential writes and for an increment of either rank. -/
def Sample.agrees (s : Sample) : Bool :=
  let a := s.before
  let (result, post) := a.unionVars s.x s.y
  a.table.rows.ranks.all (fun k => decide (k.toNat + 1 < 2^8)) &&
    decide (a.table.undo.length + 2 < 2^64) &&
    decide (failureOf result = s.failure) && decide (post = s.after)

end Blood.Compiler.Infer
