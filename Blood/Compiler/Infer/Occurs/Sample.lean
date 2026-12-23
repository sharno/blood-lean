import Blood.Compiler.Infer.Occurs.Machine
import Blood.Compiler.Infer.Resolve.Certificate

namespace Blood.Compiler.Infer.Occurs

/-- The entire measured input and result of one search. -/
structure Sample where
  /-- Body type table in its physical order. -/
  nodes : List Ty
  /-- All columns and scratch fields before executing the procedure. -/
  before : State
  /-- Variable whose representative is sought. -/
  variableId : Var
  /-- Starting type, possibly outside the table. -/
  target : TypeId
  /-- Observed answer. -/
  result : Bool
  /-- All columns and scratch fields after returning. -/
  after : State
deriving DecidableEq

/-- Recheck every precondition on the recorded input, then check all
observable effects independently of the compiler's boolean answer. -/
def Sample.agrees (s : Sample) : Bool :=
  let a := s.before.arena
  let scratch := s.before.scratch
  checks s.nodes a &&
    decide (s.nodes.length + a.table.rows.slots.length < 2^64) &&
    decide (1 + edges s.nodes < 2^64) &&
    scratch.seen.all (fun x => decide (x.toNat ≤ scratch.gen.toNat)) &&
    decide (s.variableId.index < a.table.rows.slots.length) &&
    decide (s.before.occurs s.nodes s.variableId s.target = some (s.result, s.after))

end Blood.Compiler.Infer.Occurs
