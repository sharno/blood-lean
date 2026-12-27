import Blood.Compiler.Infer.Unify.Probe.Cache

namespace Blood.Compiler.Infer.Unify.Probe
open Occurs (State)
open Unify.Step (Env)
open Unify.Source (Scope read dest seen)
open Prove.Source.Typed.Control (Query Stmt Routine Exit unbind)

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- Equal IDs return before inspecting either node. Distinct absent
IDs produce false with an unchanged cache. -/
def checkRows (lib : Library) (f : Frame) (s : State) (m : Memo) : Option Answer :=
  if f.pair.left = f.pair.right then some (true, s, m)
  else match f.goal.nodes[f.pair.left.index]?, f.goal.nodes[f.pair.right.index]? with
    | some a, some b => loaded lib f a b s m
    | none, _ | _, none => some (false, s, m)

variable (lib : Library) (f : Frame) (s : State) (m : Memo)

private theorem bounds :
    Prove.Source.Typed.Term.eval (runtime lib).toMeaning
      (.either (.two .ge (.one .index (read "ra")) (.one .count (read "types")))
        (.two .ge (.one .index (read "rb")) (.one .count (read "types"))))
      (f.stripped s m) = some (decide (f.goal.nodes.length ≤ f.pair.left.index ∨
        f.goal.nodes.length ≤ f.pair.right.index)) := by
  simp [runtime, Source.meaning, Source.read, Prove.Source.resolve, Prove.Source.Ref.get,
    Prove.Source.Typed.Term.eval, Frame.stripped, initial, ge_iff_le]
  split <;> rename_i h <;> simp [h]

theorem resolved_eq :
    resolved.run (Query.runtime (runtime lib)) 0 (f.stripped s m) =
      returned f.stripped (checkRows lib f s m) := by
  have equal : Prove.Source.Typed.Term.eval (runtime lib).toMeaning
      (.two .same (read "ra") (read "rb")) (f.stripped s m) =
      some (decide (f.pair.left = f.pair.right)) := rfl
  rw [resolved, Stmt.run, checkRows]
  erw [equal]
  simp only [Option.bind_eq_bind, Option.bind_some, id_eq, decide_eq_true_eq]
  split
  · rfl
  rw [Stmt.run]
  erw [bounds lib f s m]
  simp only [Option.bind_eq_bind, Option.bind_some, id_eq, decide_eq_true_eq]
  split
  · next bad =>
    rcases bad with missing | missing
    · rw [List.getElem?_eq_none missing]
      rfl
    · rw [List.getElem?_eq_none missing]
      cases f.goal.nodes[f.pair.left.index]? <;> rfl
  · next good =>
    have left := List.getElem?_eq_getElem (Nat.lt_of_not_ge (not_or.mp good).1)
    have right := List.getElem?_eq_getElem (Nat.lt_of_not_ge (not_or.mp good).2)
    have getLeft : Prove.Source.Typed.Term.eval (runtime lib).toMeaning
        (.two .atNode (read "types") (.one .index (read "ra"))) (f.stripped s m) =
        f.goal.nodes[f.pair.left.index]? := rfl
    rw [Stmt.run]
    erw [getLeft]
    rw [left, right, Option.bind_eq_bind, Option.bind_some, Stmt.run]
    have getRight (a : Ty) : Prove.Source.Typed.Term.eval (runtime lib).toMeaning
        (Γ := ("na", Source.Kind.node) :: heads)
        (.two .atNode (read "types") (.one .index (read "rb"))) (a, f.stripped s m) =
        f.goal.nodes[f.pair.right.index]? := rfl
    erw [getRight, right, Option.bind_eq_bind, Option.bind_some]
    erw [inspect_eq lib f f.goal.nodes[f.pair.left.index] f.goal.nodes[f.pair.right.index] s m]
    dsimp only
    cases loaded lib f f.goal.nodes[f.pair.left.index] f.goal.nodes[f.pair.right.index] s m <;> rfl

end Blood.Compiler.Infer.Unify.Probe
