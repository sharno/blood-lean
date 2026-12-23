import Blood.Compiler.Own.Euler.Step

namespace Blood.Compiler.Own.Euler
open Prove.Source (Ref resolve Environment)
open Prove.Source.Typed (Language Meaning Mutable Effects Flow Result Cmd)
open Surface (Expr)
open Prove.Source.Typed (unbind follow each loop)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {d : Input} {r id : Id} {k : Nat} {w : Work} {s : Ledger} {cell : Cell}
open Forest (ticks roots walk)

/-- Consume all pending children and stop just before popping their
parent. The right side can continue for any additional number of steps.
Every recursive call receives a cursor bounded by the current clock. -/
theorem siblings {f : Forest} (budget n : Nat)
    (layout : f.embeds d.cells = true) (valid : d.cells[id.index]? = some cell)
    (pending : cell.children.drop k = f.roots) (bound : k ≤ s.clock)
    (room : s.clock + f.ticks < 2^32) :
    drive budget (n + f.ticks) (d.frame r (.frame id k w) s) =
      drive budget n (d.frame r (.frame id (k + f.roots.length) w) (f.walk s)) := by
  induction f generalizing n id k w s cell with
  | nil => simp [ticks, roots, walk]
  | cons m sub rest ih il =>
    obtain ⟨live, inner, later⟩ := Forest.embeds_cons.mp layout
    rw [ticks] at room
    rw [roots] at pending
    have head : cell.children[k]? = some m.id := by
      rw [← List.head?_drop, pending]
      rfl
    have tail : cell.children.drop (k+1) = rest.roots := by
      rw [← List.drop_drop, pending]
      rfl
    let start := s.enter m.id
    let middle := sub.walk start
    have opened : start.clock = s.clock + 1 := rfl
    have finished : middle.clock = s.clock + 1 + sub.ticks := Forest.clock_walk sub start
    have closed : (middle.leave m.id).clock = middle.clock + 1 := rfl
    have count : n + (Forest.cons m sub rest).ticks =
        ((n + rest.ticks + 1) + sub.ticks) + 1 := by rw [ticks]; omega
    rw [count, down budget _ valid head live (by omega) (by omega)]
    have childrenDone := ih (s := start) (id := m.id) (w := .frame id (k+1) w)
      (k := 0) (n + rest.ticks + 1) inner live rfl (Nat.zero_le _) (by omega)
    rw [childrenDone, up (s := middle) budget _ live (by simp) (by omega)]
    rw [il (s := middle.leave m.id) n later valid tail (by omega) (by omega)]
    simp [roots, walk, Nat.add_assoc, Nat.add_comm 1, start, middle]

end Blood.Compiler.Own.Euler
