import Blood.Compiler.Own.Stack

namespace Blood.Compiler.Own
open Overlap (Key aliases)

/-- Mutable part of the iterative Euler pass. -/
structure Machine where
  /-- The two stacks and the top-level iterator. -/
  work : Work
  /-- Mutable time columns. -/
  marks : Ledger

namespace Machine

/-- One u32 clock increment and one write. A bad id, exhausted clock
or attempted extra tick after termination produces no successor. -/
def tick (d : Table) (s : Machine) : Option Machine := do
  guard (s.marks.clock + 1 < 2^32)
  match ← s.work.inspect d with
  | .done => none
  | .enter id outer =>
    let _ ← d[id.index]?
    return ⟨.frame id 0 outer, s.marks.enter id⟩
  | .leave id outer =>
    let _ ← d[id.index]?
    return ⟨outer, s.marks.leave id⟩

/-- Require exactly the stated number of writes. -/
def run (d : Table) : Nat → Machine → Option Machine
  | 0, s => some s
  | n+1, s => (tick d s).bind (run d n)

theorem run_add (d : Table) (a b : Nat) (s : Machine) :
    run d (a + b) s = (run d a s).bind (run d b) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add, run, run, Option.bind_assoc]
    exact congrArg (Option.bind (tick d s)) (funext ih)

variable {d : Table} {id : Id} {w outer : Work} {s : Ledger} {cell : Cell}

theorem push (room : s.clock + 1 < 2^32) (find : w.inspect d = some (.enter id outer))
    (read : d[id.index]? = some cell) :
    tick d ⟨w, s⟩ = some ⟨.frame id 0 outer, s.enter id⟩ := by
  simp [tick, room, guard, find, read]

theorem pop (room : s.clock + 1 < 2^32) (find : w.inspect d = some (.leave id outer))
    (read : d[id.index]? = some cell) :
    tick d ⟨w, s⟩ = some ⟨outer, s.leave id⟩ := by
  simp [tick, room, guard, find, read]

open Forest in
/-- Each pending forest is consumed completely. Descending increments the
parent cursor once, returning to the updated frame after the child. This
also proves termination and absence of out-of-range path table accesses. -/
theorem executes {f : Forest} (consistent : f.embeds d = true)
    (pending : w.pending d = some f.roots) (room : s.clock + f.ticks < 2^32) :
    run d f.ticks ⟨w, s⟩ = some ⟨w.advance f.roots.length, f.walk s⟩ := by
  induction f generalizing s w with
  | nil => simp [ticks, roots, walk, Work.zero, run]
  | cons n sub rest ih il =>
    obtain ⟨read, inner, later⟩ := embeds_cons.mp consistent
    obtain ⟨next, tail⟩ := Work.ready (i := n.id) (is := rest.roots) pending
    let parent := w.advance 1
    let start := s.enter n.id
    let middle := sub.walk start
    let down := Work.frame n.id 0 parent
    rw [ticks] at room
    have entered : start.clock = s.clock + 1 := rfl
    have returned : middle.clock = s.clock + 1 + sub.ticks := clock_walk sub start
    have first := push (s := s) (by omega) next read
    have ready : down.pending d = some sub.roots := by simp [down, Work.pending, read]
    have body := ih (s := start) inner ready (by omega)
    have done : (down.advance sub.roots.length).inspect d = some (.leave n.id parent) :=
      Work.finished read parent
    have last := pop (s := middle) (by omega) done read
    have back : (middle.leave n.id).clock = middle.clock + 1 := rfl
    have suffixRun := il (s := middle.leave n.id) later tail (by omega)
    have count : (cons n sub rest).ticks = sub.ticks + (rest.ticks + 1) + 1 := by
      rw [ticks]
      omega
    rw [count, run, first, Option.bind_some, run_add, body, Option.bind_some,
        run, last, Option.bind_some, suffixRun, Work.add]
    simp [roots, walk, middle, start, Nat.add_comm 1]

end Machine

end Blood.Compiler.Own
