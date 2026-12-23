import Blood.Compiler.Own.Euler.State

namespace Blood.Compiler.Own.Euler
open Prove.Source (Ref resolve Environment)
open Prove.Source.Typed (Language Meaning Mutable Effects Flow Result Cmd)
open Surface (Expr)
open Prove.Source.Typed (unbind follow each loop)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {d : Input} {r id : Id} {k : Nat} {w : Work} {s : Ledger} {cell : Cell}

/-- Both pops in the else arm succeed. The cursor stack is never
shorter than the id stack at this point. -/
theorem pop (budget : Nat) (valid : d.cells[id.index]? = some cell)
    (room : s.clock + 1 < 2^32) :
    close (ascend.run semantics budget (d.top r id k w s)) =
      some (.normal, d.frame r w (s.leave id)) := by
  have written := tout valid s
  simp [ascend, close, Input.top, Input.frame, Input.state, ids, cursors,
    Prove.Source.Typed.Cmd.run, Prove.Source.Typed.Term.eval, semantics,
    read, dest, resolve, Ref.set, Ref.get, follow, unbind, written, room]
  rfl

/-- The child read uses the current cursor. Its increment goes into
the old top before the fresh zero cursor is appended. -/
theorem push {child : Id} {sub : Cell} (budget : Nat)
    (valid : d.cells[id.index]? = some cell)
    (found : cell.children[k]? = some child) (live : d.cells[child.index]? = some sub)
    (fits : k + 1 < 2^64) (room : s.clock + 1 < 2^32) :
    close (descend.run semantics budget (d.top r id k w s)) =
      some (.normal, d.frame r (.frame child 0 (.frame id (k+1) w)) (s.enter child)) := by
  have written := tin live s
  have slot : update .cursor (cursors w ++ [k]) (ids w).length (k+1) =
      some (cursors w ++ [k+1]) :=
    (ite_eq_left (by simp [lengths])).trans (congrArg some (advance_cursor w k))
  have childrenAt : ((d.tree s).cells.map Cell.children)[id.index]? = some cell.children := by
    simp [Input.tree, valid]
  simp [descend, children, close, Input.top, Input.frame, Input.state, ids, cursors,
    Prove.Source.Typed.Cmd.run, Prove.Source.Typed.Term.eval, semantics,
    read, dest, resolve, Ref.set, Ref.get, follow, unbind, childrenAt, found, fits, room, written, slot]
  rfl

end Blood.Compiler.Own.Euler
