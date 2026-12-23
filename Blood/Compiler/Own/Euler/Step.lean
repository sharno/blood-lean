import Blood.Compiler.Own.Euler.Branches

namespace Blood.Compiler.Own.Euler
open Prove.Source (Ref resolve Environment)
open Prove.Source.Typed (Language Meaning Mutable Effects Flow Result Cmd)
open Surface (Expr)
open Prove.Source.Typed (unbind follow each loop)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {d : Input} {r id : Id} {k : Nat} {w : Work} {s : Ledger} {cell : Cell}

/-- The four let-bindings access the same frame and preserve all other
locals. There is only one evaluation of the child-count guard. -/
theorem branch (budget : Nat) (valid : d.cells[id.index]? = some cell) :
    step.run semantics budget (d.frame r (.frame id k w) s) =
      if k < cell.children.length then close (descend.run semantics budget (d.top r id k w s))
      else close (ascend.run semantics budget (d.top r id k w s)) := by
  have childrenAt : ((d.tree s).cells.map Cell.children)[id.index]? = some cell.children := by
    simp [Input.tree, valid]
  have cursor : (cursors w ++ [k])[(ids w).length]? = some k := by
    rw [lengths, List.getElem?_concat_length]
  by_cases within : k < cell.children.length <;>
    simp [step, children, close, Input.top, Input.frame, Input.state, ids, cursors,
      Prove.Source.Typed.Cmd.run, Prove.Source.Typed.Term.eval, semantics, read, dest,
      resolve, Ref.get, -List.getElem?_map, childrenAt, cursor, within]

/-- The while loop may use any fixed command budget and its own
remaining iteration count. -/
def drive (budget remaining : Nat) (env : semantics.Env inside) :=
  loop running (step.run semantics budget) remaining env

theorem empty (budget remaining : Nat) (d : Input) (r : Id) (rs : List Id) (s : Ledger) :
    drive budget remaining (d.frame r (.roots rs) s) =
      some (.normal, d.frame r (.roots rs) s) := by
  cases remaining <;> simp [drive, loop, running_empty]

/-- One full iteration in the presence of an unvisited child. -/
theorem down {child : Id} {sub : Cell} (budget n : Nat)
    (valid : d.cells[id.index]? = some cell)
    (found : cell.children[k]? = some child) (live : d.cells[child.index]? = some sub)
    (fits : k + 1 < 2^64) (room : s.clock + 1 < 2^32) :
    drive budget (n+1) (d.frame r (.frame id k w) s) =
      drive budget n (d.frame r (.frame child 0 (.frame id (k+1) w)) (s.enter child)) := by
  have within := (List.getElem?_eq_some_iff.mp found).choose
  unfold drive
  rw [loop, running_frame]
  simp only [Option.bind_eq_bind, Option.bind_some, ite_true]
  rw [branch budget valid, ite_eq_left within, push budget valid found live fits room]
  rfl

/-- One full iteration after the last child. -/
theorem up (budget n : Nat) (valid : d.cells[id.index]? = some cell)
    (endOfList : cell.children.length ≤ k) (room : s.clock + 1 < 2^32) :
    drive budget (n+1) (d.frame r (.frame id k w) s) =
      drive budget n (d.frame r w (s.leave id)) := by
  unfold drive
  rw [loop, running_frame]
  simp only [Option.bind_eq_bind, Option.bind_some, ite_true]
  rw [branch budget valid, ite_eq_right (Nat.not_lt.mpr endOfList), pop budget valid room]
  rfl

end Blood.Compiler.Own.Euler
