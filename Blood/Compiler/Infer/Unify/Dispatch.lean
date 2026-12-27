import Blood.Compiler.Infer.Unify.Agreement
import Blood.Compiler.Infer.Unify.Depth

/-! Give each decision the facts needed to justify its primitive calls.
Only concrete comparisons need a depth bound for smaller equations. -/
namespace Blood.Compiler.Infer.Unify
open Occurs (State)

/-- Preconditions of the chosen operation on already-resolved heads. -/
inductive Supported (a : Arena) (g : Goal) (n : Nat) : Plan → Prop where
  /-- Success without any state change. -/
  | done (fits : Fits g.nodes g.sigs a g.rel g.left g.right) : Supported a g n .done
  /-- No recursive call. -/
  | mismatch : Supported a g n .mismatch
  /-- A failed comparison with an extra diagnostic check. -/
  | hint : Supported a g n .hint
  /-- Both variables really are free roots of their classes. -/
  | union {x y : Var} {k h : Constraint}
      (lhs : g.nodes[g.left.index]? = some (.infer x.index))
      (rhs : g.nodes[g.right.index]? = some (.infer y.index))
      (left : Free a x x k) (right : Free a y y h) : Supported a g n (.union x y)
  /-- The assignment consumes the correct target after stripping. -/
  | bindLeft {x : Var} {k : Constraint} (hit : g.nodes[g.left.index]? = some (.infer x.index))
      (free : Free a x x k) : Supported a g n (.bind x (strip g.nodes g.right g.rel))
  /-- The actual variable receives the expected type exactly. -/
  | bindRight {x : Var} {k : Constraint} (hit : g.nodes[g.right.index]? = some (.infer x.index))
      (free : Free a x x k) : Supported a g n (.bind x g.left)
  /-- Matched views consume a child from each side in one call. -/
  | peelBoth {u v : TypeId} (read : g.rel = .read)
      (left : g.nodes[g.left.index]? = some (.view u.index))
      (right : g.nodes[g.right.index]? = some (.view v.index))
      (room : Enough g.nodes a ⟨u, v⟩ n) : Supported a g n (.peel ⟨u, v⟩)
  /-- Borrow a plain value under the exact policy, even for an unknown actual. -/
  | borrow {u : TypeId} (read : g.rel = .read)
      (hit : g.nodes[g.left.index]? = some (.view u.index))
      (room : Enough g.nodes a ⟨u, g.right⟩ n) : Supported a g n (.borrow u)
  /-- Read recursion past the supplied view. -/
  | peelRight {u : TypeId} (read : g.rel = .read)
      (hit : g.nodes[g.right.index]? = some (.view u.index))
      (room : Enough g.nodes a ⟨g.left, u⟩ n) : Supported a g n (.peel ⟨g.left, u⟩)
  /-- Every sibling gets the same budget. -/
  | concrete {l r : Ty} (lhs : g.nodes[g.left.index]? = some l)
      (rhs : g.nodes[g.right.index]? = some r) (lc : variableOf l = none)
      (rc : variableOf r = none) (room : ∀ p ∈ children l r, Enough g.nodes a p n) :
      Supported a g n (.concrete l r)

variable {x y : TypeId} {s : State} {g : Goal} {a : Arena} {l r : Ty} {n : Nat} {u : TypeId}

theorem view_iff : view l = some u ↔ l = .view u.index := by
  cases l <;> cases u <;> simp [view]

private theorem concrete_cases (ok : Ready g.nodes a) (wf : Acyclic g.nodes a)
    (room : Enough g.nodes a g.pair (n+1))
    (lhs : g.nodes[g.left.index]? = some l) (rhs : g.nodes[g.right.index]? = some r)
    (lc : variableOf l = none) (rc : variableOf r = none) :
    Supported a g n (match g.rel, view l, view r with
      | .read, some x, some y => .peel ⟨x, y⟩
      | .read, some x, none => .borrow x
      | .read, none, some child => .peel ⟨g.left, child⟩
      | .exact, some _, none | .exact, none, some _ | .write, some _, none
      | .write, none, some _ => .hint
      | _, none, none | .exact, some _, some _ | .write, some _, some _ => .concrete l r) := by
  have both := Supported.concrete (a := a) (g := g) (n := n) lhs rhs lc rc
    (fun _ mem => room.both ok wf lhs rhs mem)
  cases rel : g.rel <;> cases lv : view l <;> cases rv : view r <;>
    first
    | exact both
    | exact .hint
    | exact .borrow rel (lhs.trans (congrArg some (view_iff.mp lv))) (room.peelLeft ok wf lhs lv)
    | (apply Supported.peelBoth rel (lhs.trans (congrArg some (view_iff.mp lv)))
        (rhs.trans (congrArg some (view_iff.mp rv)))
       apply room.both ok wf lhs rhs
       simp [view_iff.mp lv, view_iff.mp rv, children, Ty.children, Ty.layer, Types.Layer.children])
    | exact .peelRight rel (rhs.trans (congrArg some (view_iff.mp rv))) (room.peelRight ok wf rhs rv)

private theorem classify_supported (ok : Ready g.nodes a) (wf : Acyclic g.nodes a)
    (lh : Resolves g.nodes a x g.left) (rh : Resolves g.nodes a y g.right)
    (room : Enough g.nodes a ⟨x,y⟩ (n+1))
    (lhs : g.nodes[g.left.index]? = some l) (rhs : g.nodes[g.right.index]? = some r) :
    Supported a g n (classify g l r) := by
  unfold classify
  split
  · next h => exact .done (.supplied h.1 (h.2 ▸ rhs))
  split
  · next h =>
      apply Supported.done
      rw [h.1]
      exact .expected (h.2 ▸ lhs)
  split
  · exact .mismatch
  cases vl : variableOf l with
  | some v =>
    rw [variableOf_iff.mp vl] at lhs
    obtain ⟨_, free⟩ := lh.infer lhs
    cases vr : variableOf r with
    | some w =>
      rw [variableOf_iff.mp vr] at rhs
      obtain ⟨_, other⟩ := rh.infer rhs
      exact .union lhs rhs free other
    | none => exact .bindLeft lhs free
  | none =>
    cases vr : variableOf r with
    | some w =>
      rw [variableOf_iff.mp vr] at rhs
      obtain ⟨_, free⟩ := rh.infer rhs
      have heads : Enough g.nodes a g.pair (n+1) := room.heads ok lh rh
      cases rel : g.rel <;> cases lv : view l <;>
        first | exact .bindRight rhs free
              | exact .borrow rel (lhs.trans (congrArg some (view_iff.mp lv)))
                  (heads.peelLeft ok wf lhs lv)
    | none => exact concrete_cases ok wf (room.heads ok lh rh) lhs rhs vl vr

/-- No assumptions on the two input IDs. A missing row is handled by
a deterministic mismatch unless the identical-ID shortcut applied. -/
theorem supported (ok : Active g.nodes s) (room : Enough g.nodes s.arena g.pair (n+1)) :
    Supported s.arena (normalized s.arena g) n (plan (normalized s.arena g)) := by
  unfold plan
  split
  · next h => exact .done (.of_eq (congrArg (norm g.nodes s.arena) h))
  split
  · next l r lhs rhs =>
      exact classify_supported ok.ready ok.acyclic (norm_resolves ok.ready lhs)
        (norm_resolves ok.ready rhs) room lhs rhs
  · exact .mismatch
  · exact .mismatch

end Blood.Compiler.Infer.Unify
