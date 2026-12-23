import Blood.Compiler.Infer.Occurs.Source.Consume

namespace Blood.Compiler.Infer.Occurs.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Routine Exit thenDo unbind dropBindings inject
  repeatMatch repeatIndex resume)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {lib : Library}

/-- Continuation selected by the body of the indexed loop. -/
def next (i : Nat) : Step → Exit Bool
  | .advance => .recur (i+1)
  | .found => .yielded true

/-- The queue bound is needed only when an actual fresh node is expanded. -/
def Fits (f : Frame) (s : State) (cur : TypeId) (n : Nat) : Prop :=
  ∀ {row : Ty}, f.nodes[cur.index]? = some row → s.scratch.visited cur.index = false →
    row.children.length ≤ n ∧ s.scratch.work.length + row.children.length < 2^64

theorem fresh_exact (lib : Library) (f : Frame) (s : State) (i : Nat) (cur : TypeId)
    (large : f.nodes.length ≤ s.scratch.seen.length) :
    fresh.eval (meaning lib) (f.row s i cur) =
      some (decide (cur.index < f.nodes.length) && !s.scratch.visited cur.index) := by
  by_cases h : cur.index < f.nodes.length
  · have slot := Nat.lt_of_lt_of_le h large
    simp [fresh, Prove.Source.Typed.Term.eval, meaning, unary, binary, read, resolve, Ref.get, Frame.row,
      Frame.entry, Frame.loop, Frame.head, Frame.inputs, h, slot, Scratch.visited]
    by_cases eq : s.scratch.seen[cur.index] = s.scratch.gen <;> simp [eq]
  · simp [fresh, Prove.Source.Typed.Term.eval, meaning, binary, read, resolve, Ref.get, Frame.row,
      Frame.entry, Frame.loop, Frame.head, Frame.inputs, h]

theorem advance_exact (lib : Library) (n : Nat) (f : Frame) (s : State) (i : Nat)
    (cur : TypeId) (room : i+1 < 2^64) :
    (show Code atRow from .recur (.two .add (read "i") (.lit .one))).run
      (runtime lib) n (f.row s i cur) = some (.recur (i+1), f.row s i cur) := by
  simp [Stmt.run, runtime, meaning, Prove.Source.Typed.Term.eval, read, resolve, Ref.get, binary,
    Frame.row, Frame.entry, room]

theorem visit_exact (linked : Implements lib) (n : Nat) (f : Frame) (s : State) (i : Nat)
    (cur : TypeId) (large : f.nodes.length ≤ s.scratch.seen.length) (room : i+1 < 2^64)
    (fits : Fits f s cur n) :
    let out := s.visit f.nodes f.needle cur.index
    visit.run (runtime lib) n (f.row s i cur) = some (next i out.1, f.row out.2 i cur) := by
  dsimp only
  rw [visit, Stmt.run, Stmt.run, State.visit]
  have guardEq : fresh.eval (runtime lib).toMeaning (f.row s i cur) = _ :=
    fresh_exact lib f s i cur large
  rw [guardEq]
  cases hit : f.nodes[cur.index]? with
  | none =>
    have out := List.getElem?_eq_none_iff.mp hit
    simp only [Nat.not_lt.mpr out, decide_false, Bool.false_and]
    exact advance_exact lib n f s i cur room
  | some row =>
    have small := (List.getElem?_eq_some_iff.mp hit).choose
    simp only [small, decide_true, Bool.true_and]
    cases new : s.scratch.visited cur.index with
    | true => exact advance_exact lib n f s i cur room
    | false =>
      obtain ⟨enough, available⟩ := fits hit new
      have ran := consume_exact linked n f s i cur hit (Nat.lt_of_lt_of_le small large) enough available
      dsimp only at ran
      simp only [Bool.not_false, Option.bind_eq_bind, Option.bind_some, runtime, meaning, id_eq,
        ↓reduceIte] at ran ⊢
      rw [ran]
      cases State.expand ⟨s.arena, s.scratch.mark cur.index⟩ f.needle row with
      | mk kind post =>
        cases kind with
        | found => rfl
        | advance => exact advance_exact lib n f post i cur room

end Blood.Compiler.Infer.Occurs.Source
