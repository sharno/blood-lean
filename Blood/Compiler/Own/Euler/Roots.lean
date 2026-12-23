import Blood.Compiler.Own.Euler.Traversal

namespace Blood.Compiler.Own.Euler
open Prove.Source (Ref resolve Environment)
open Prove.Source.Typed (Language Meaning Mutable Effects Flow Result Cmd)
open Surface (Expr)
open Prove.Source.Typed (unbind follow each loop)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {d : Input} {r id : Id} {k : Nat} {w : Work} {s : Ledger} {cell : Cell}
open Forest (ticks roots walk)

/-- Every new root starts on empty stacks and with a fresh zero cursor. -/
theorem start (budget : Nat) (valid : d.cells[r.index]? = some cell)
    (room : s.clock + 1 < 2^32) :
    root.run semantics budget (r, d.state (.roots []) s) =
      unbind (drive budget budget (d.frame r (.frame r 0 (.roots [])) (s.enter r))) := by
  have written := tin valid s
  simp [root, drive, Input.frame, Input.state, ids, cursors,
    Prove.Source.Typed.Cmd.run, Prove.Source.Typed.Term.eval, semantics,
    read, dest, resolve, Ref.set, Ref.get, follow, written, room]
  rfl

/-- The inner loop for this one root always reaches the false guard,
leaving both stacks empty, even with extra budget. -/
theorem tree {m : Node} {sub : Forest} {budget : Nat}
    (entry : d.cells[m.id.index]? = some ⟨m.addr, sub.roots⟩)
    (layout : sub.embeds d.cells = true) (enough : sub.ticks + 1 ≤ budget)
    (room : s.clock + sub.ticks + 2 < 2^32) :
    root.run semantics budget (m.id, d.state (.roots []) s) =
      some (.normal, (m.id, d.state (.roots []) ((sub.walk (s.enter m.id)).leave m.id))) := by
  let n := budget - (sub.ticks + 1)
  let initial := s.enter m.id
  let final := sub.walk initial
  have opened : initial.clock = s.clock + 1 := rfl
  have finished : final.clock = s.clock + 1 + sub.ticks := Forest.clock_walk sub initial
  have consumed := siblings (w := .roots []) (r := m.id) (s := initial) (k := 0)
    budget (n+1) layout entry rfl (Nat.zero_le _) (by omega)
  rw [show n + 1 + sub.ticks = budget by omega] at consumed
  rw [start budget entry (by omega), consumed, up (s := final) budget _ entry
    (by simp) (by omega), empty]
  rfl

/-- The outer vector loop visits roots in the captured source order. -/
theorem outer {f : Forest} {budget : Nat}
    (layout : f.embeds d.cells = true) (enough : f.ticks ≤ budget)
    (room : s.clock + f.ticks < 2^32) :
    each (root.run semantics budget) f.roots (d.state (.roots []) s) =
      some (.normal, d.state (.roots []) (f.walk s)) := by
  induction f generalizing s with
  | nil => rfl
  | cons m sub rest _ il =>
    obtain ⟨read, inner, later⟩ := Forest.embeds_cons.mp layout
    rw [ticks] at enough room
    have time : ((sub.walk (s.enter m.id)).leave m.id).clock = s.clock + 1 + sub.ticks + 1 :=
      congrArg (· + 1) (Forest.clock_walk sub (s.enter m.id))
    rw [roots, walk, each, tree read inner (by omega) (by omega)]
    exact il later (by omega) (by omega)

end Blood.Compiler.Own.Euler
