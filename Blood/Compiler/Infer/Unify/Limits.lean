import Blood.Compiler.Infer.Unify.Correct
import Blood.Compiler.Infer.Bind.Source.Contract

namespace Blood.Compiler.Infer.Unify
open Occurs (State)

/-- Three word-sized budgets for the whole invocation. The wrapper
accounts for the extra mark separately, before entering recursion. -/
structure Limits (nodes : List Ty) (a : Arena) : Prop where
  /-- Resolution and work-queue arithmetic. -/
  room : Occurs.Source.Room nodes a
  /-- Current journal entries plus two per unassigned root. -/
  trail : trailBound a < 2^64

variable {nodes : List Ty} {a b : Arena} {v : Var} {k : Constraint} {s p : State}
  {g : Goal} {out : Response}

namespace Limits

/-- A caller can bound the simpler physical length without counting free roots. -/
theorem of_length (room : Occurs.Source.Room nodes a)
    (len : a.table.undo.length + 2 * a.table.rows.slots.length < 2^64) : Limits nodes a :=
  ⟨room, Nat.lt_of_le_of_lt (trailBound_le a) len⟩

theorem enter (bounds : Limits nodes s.arena) : Limits nodes (Unify.enter s).arena :=
  ⟨⟨bounds.room.hops, bounds.room.queue⟩, bounds.trail⟩

private theorem later (bounds : Limits nodes a) (inc : Extends a b)
    (le : trailBound b ≤ trailBound a) : Limits nodes b := by
  obtain ⟨_, same, _⟩ := inc
  exact ⟨⟨by rw [same.count]; exact bounds.room.hops, bounds.room.queue⟩,
    Nat.lt_of_le_of_lt le bounds.trail⟩

theorem after (bounds : Limits nodes s.arena) (step : Progress nodes s p) :
    Limits nodes p.arena := bounds.later step.extendsArena step.trail

theorem next (bounds : Limits g.nodes s.arena) (done : Outcome s g out) :
    Limits g.nodes out.2.arena := bounds.later done.extendsArena done.trail

/-- No slack is required when there are no free roots. The actual
precondition for the primitive follows from its free argument. -/
theorem space (bounds : Limits nodes a) (free : Free a v v k) : Rule.Space a :=
  fun _ => Nat.lt_of_le_of_lt (trailBound_free free) bounds.trail

theorem solver (bounds : Limits nodes s.arena) (ok : Active nodes s) (free : Free s.arena v v k) :
    Solver.Valid nodes s :=
  ⟨ok.ready, ok.ranked, ok.stamps, bounds.room, bounds.space free⟩

end Limits

/-- The same progress guarantee holds for a completed call at any
depth, even if it was below the body's uniform depth bound. -/
theorem solve_progress {n : Nat} {m : Memo} {result : Result} (ok : Active g.nodes s)
    (ran : solve n s m g = some result) : Progress g.nodes s result.state := by
  obtain ⟨_, done, step, _⟩ := sufficient (g := g) (m := m) ok (n := max n (budget g.nodes))
    (Nat.le_max_right ..)
  rw [stable (Nat.le_max_left ..) ran] at done
  cases done
  exact step

end Blood.Compiler.Infer.Unify
