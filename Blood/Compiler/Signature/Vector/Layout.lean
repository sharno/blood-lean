import Blood.Compiler.Signature.Vector.Discard

namespace Blood.Compiler.Signature.Vector
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)
open Prove.Source.Typed.Control (unbind thenDo)

variable {f : Form}

/-- The retained prefix ends at w. The unread suffix starts at r.
The gap may contain arbitrary obsolete entries, including the
ordinary root path used as the replacement value. -/
structure Layout (n r : Nat) (s : Compact.State) (rest gap : List ParamPath)
    (stack : List Nat) : Prop where
  /-- The stack points only inside the retained prefix. -/
  points : Points s.kept stack s.stack
  /-- Its length bounds the number of possible pops. -/
  depth : stack.length ≤ r
  /-- The promoted vector has at most one entry per consumed input. -/
  transfers : s.moved.length ≤ r
  /-- The next read is just after the gap. -/
  cursor : (s.kept ++ gap).length = r
  /-- The backing vector retains its original length until truncation. -/
  size : r + rest.length = n

/-- A concrete state implements the logical scan at an arbitrary cursor. -/
def Stores (job : Job f) (n r : Nat) (s : Compact.State) (rest : List ParamPath)
    (env : Env (cursors f)) : Prop :=
  ∃ gap stack, Layout n r s rest gap stack ∧
    env = state n s.kept.length stack ((s.kept ++ gap) ++ rest) (job.argument s.moved)

variable {job : Job f} {s : Compact.State} {n r : Nat} {p : ParamPath}
    {rest gap active : List ParamPath} {stack after : List Nat}

theorem Layout.fresh (layout : Layout n r s (p :: rest) gap stack)
    (shorter : after.length ≤ stack.length) (next : Points s.kept after active) :
    Layout n (r+1) ⟨s.kept ++ [p], p :: active, s.moved⟩ rest
      (shifted gap) (after ++ [s.kept.length]) := by
  obtain ⟨_, depth, transfers, cursor, size⟩ := layout
  simp only [List.length_append, List.length_cons] at cursor size
  refine ⟨next.add p, ?_, Nat.le_succ_of_le transfers, ?_, by omega⟩
  · simp; omega
  · simp; omega

theorem Layout.skip (layout : Layout n r s (p :: rest) gap stack) (x q : ParamPath)
    (shorter : after.length ≤ stack.length) (next : Points s.kept after active) :
    Layout n (r+1) ⟨s.kept, active, if p = q then s.moved else s.moved ++ [p]⟩
      rest (gap ++ [x]) after := by
  obtain ⟨_, depth, transfers, cursor, size⟩ := layout
  simp only [List.length_append, List.length_cons] at cursor size
  refine ⟨next, by omega, ?_, ?_, ?_⟩
  · split <;> simp <;> omega
  · simp; omega
  · omega

/-- A range consumes normal completion or continue. Neither can be
confused with a break or an early function return. -/
def Advances (result : Outcome (Env (cursors f)) Unit) (next : Env (cursors f)) : Prop :=
  result = some (.normal, next) ∨ result = some (.skip, next)

variable {eq : Equality} {lib : Calls} {sorter : Sorter} {imports : Imports}

/-- Execution of the actual range body, dropping its local r on exit. -/
def cycle (eq : Equality) (lib : Calls) (sorter : Sorter) (imports : Imports)
    (n r : Nat) (env : Env (cursors f)) : Outcome (Env (cursors f)) Unit :=
  unbind (step.run (runtime eq lib sorter imports) n (r, env))

theorem cycle_ok (ok : Code.Comparisons lib) (cap : job.reserved + n < 2^64)
    {env : Env (cursors f)} (stored : Stores job n r s (p :: rest) env) :
    ∃ next, Advances (cycle eq lib sorter imports n r env) next ∧
      Stores job n (r+1) (s.step job.mode p) rest next := by
  obtain ⟨gap, stack, layout, rfl⟩ := stored
  have size := layout.size
  rw [List.length_cons] at size
  have depth := layout.depth
  have transfer := layout.transfers
  have cursor := layout.cursor
  have atR := read_boundary (s.kept ++ gap) p rest
  have front : s.kept <+: (s.kept ++ gap) ++ p :: rest := by
    rw [List.append_assoc]
    exact List.prefix_append _ _
  subst r
  obtain ⟨after, popped, live, shorter⟩ := run_prune (eq := eq) (sorter := sorter)
    (imports := imports) (fuel := n) (n := n) (w := s.kept.length)
    (arg := job.argument s.moved) ok layout.points atR front (by omega)
  have test := run_covered (eq := eq) (n := n) (w := s.kept.length)
    job s.moved ok live front atR
  rw [cycle, step, Stmt.run]
  erw [popped]
  simp only [thenDo, Option.bind_eq_bind, Option.bind_some]
  rw [Stmt.run, Stmt.run]
  erw [test]
  rw [Compact.State.step, Compact.State.place]
  cases hit : Compact.representative job.mode p (Compact.prune p s.stack) with
  | none =>
    have w := List.length_append (as := s.kept) (bs := gap)
    have kept := run_keep (eq := eq) (lib := lib) (sorter := sorter) (imports := imports)
      (n := n) (fuel := n) (kept := s.kept) (gap := gap) (stack := after)
      (arg := job.argument s.moved) rest p (by omega) (by omega)
    refine ⟨_, Or.inl ?_, shifted gap, after ++ [s.kept.length], layout.fresh shorter live, rfl⟩
    simp only [runtime, meaning, Option.isSome_none, Option.bind_eq_bind, Option.bind_some, id_eq,
      Bool.false_eq_true, ite_false, thenDo, pure]
    erw [kept]
    simp [unbind, frame, state]
  | some q =>
    have readTop := representative_read (eq := eq) (lib := lib)
      (n := n) (r := (s.kept ++ gap).length) (w := s.kept.length)
      (arg := job.argument s.moved) live front hit
    obtain ⟨x, discarded⟩ := run_discard (sorter := sorter) (imports := imports)
      (fuel := n) ok job s.moved readTop (by omega)
    refine ⟨_, Or.inr ?_, gap ++ [x], after, layout.skip x q shorter live, rfl⟩
    erw [discarded]
    simp [thenDo, runtime, meaning, unbind, frame, state]

end Blood.Compiler.Signature.Vector
