import Blood.Compiler.Own.Euler.Code

namespace Blood.Compiler.Own.Euler
open Prove.Source (Ref resolve Environment)
open Prove.Source.Typed (Language Meaning Mutable Effects Flow Result Cmd)
open Surface (Expr)

/-- Concrete Vec<OwnPathId> in the order read by the source code. -/
def ids : Work → List Id
  | .roots _ => []
  | .frame i _ w => ids w ++ [i]

/-- Separate Vec<u64>. The source reads it using the other stack's length. -/
def cursors : Work → List Nat
  | .roots _ => []
  | .frame _ k w => cursors w ++ [k]

theorem lengths (w : Work) : (ids w).length = (cursors w).length := by
  induction w with
  | roots => rfl
  | frame i k w ih => simp [ids, cursors, ih]

/-- Immutable input captured by the for loop. -/
structure Input where
  /-- Physical key and child columns. -/
  cells : Table
  /-- Root order at function entry. -/
  roots : List Id

/-- The current tree, keeping the immutable fields intact. -/
def Input.tree (d : Input) (s : Ledger) : Tree := ⟨d.cells, d.roots, s.stamps⟩

/-- The mutable environment as seen between successive roots. -/
def Input.state (d : Input) (w : Work) (s : Ledger) : semantics.Env stacks :=
  (cursors w, ids w, s.clock, d.tree s, ())

/-- The mutable environment as seen at the while guard. -/
def Input.frame (d : Input) (r : Id) (w : Work) (s : Ledger) : semantics.Env inside :=
  (r.index, r, d.state w s)

/-- The environment immediately before deciding whether to push or pop. -/
def Input.top (d : Input) (r id : Id) (k : Nat) (w : Work) (s : Ledger) : semantics.Env current :=
  (k, id.index, id, (ids w).length, d.frame r (.frame id k w) s)

/-- Simultaneous removal of the four local bindings after either branch. -/
def close (out : Result (semantics.Env current)) : Result (semantics.Env inside) :=
  Prove.Source.Typed.unbind (Prove.Source.Typed.unbind
    (Prove.Source.Typed.unbind (Prove.Source.Typed.unbind out)))

/-- While guard used by the interpreter. -/
def running (env : semantics.Env inside) : Option Bool :=
  (more.eval semantics.toMeaning env).map semantics.test

theorem running_empty (d : Input) (r : Id) (rs : List Id) (s : Ledger) :
    running (d.frame r (.roots rs) s) = some false := rfl

theorem running_frame (d : Input) (r id : Id) (k : Nat) (w : Work) (s : Ledger) :
    running (d.frame r (.frame id k w) s) = some true := by
  change (some (decide ((ids w ++ [id]).length > 0))) = _
  simp

/-- Overwriting stack_next[top] cannot disturb any other frame. -/
theorem advance_cursor (w : Work) (k : Nat) :
    (cursors w ++ [k]).set (ids w).length (k+1) = cursors w ++ [k+1] := by
  rw [lengths, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
  rfl

/-- The two timestamp writes have no dependence on the stale value of
the field being changed. -/
theorem tin {d : Input} {id : Id} {c : Cell} (read : d.cells[id.index]? = some c)
    (s : Ledger) :
    update .enter (d.tree s) id.index s.clock = some (d.tree (s.enter id)) := by
  simp only [update, write, Input.tree, read, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem tout {d : Input} {id : Id} {c : Cell} (read : d.cells[id.index]? = some c)
    (s : Ledger) :
    update .leave (d.tree s) id.index s.clock = some (d.tree (s.leave id)) := by
  simp only [update, write, Input.tree, read, Option.bind_eq_bind, Option.bind_some]
  rfl

end Blood.Compiler.Own.Euler
