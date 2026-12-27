import Blood.Compiler.Infer.Unify.Children

namespace Blood.Compiler.Infer.Unify
open Occurs (State)

variable {g : Goal} {s : State} {m : Memo} {n : Nat} {go : Go} {v w : Var}
  {k h : Constraint} {x y : TypeId} {op : Plan}

/-- Handle either orientation without assuming read, write or exact are
symmetric. The binding itself always produces identical resolved heads. -/
theorem bind_total (ok : Active g.nodes s)
    (hit : g.nodes[x.index]? = some (.infer v.index)) (free : Free s.arena v v k) :
    Completes g s m (fun a => norm g.nodes a x = norm g.nodes a y)
      (perform go g s m (.bind v y)) := by
  obtain ⟨⟨answer, after⟩, ran, spec⟩ := State.bind_correct ok.ready ok.ranked ok.stamps free y
  have progress := ok.bind free ran spec
  refine ⟨⟨answer, after, m⟩, by rw [perform, ran]; rfl, progress, ?_⟩
  intro success prior
  change answer = .ok () at success
  subst answer
  obtain ⟨t, target, aliases⟩ := spec.binding.solved free
  refine ⟨?_, prior.later progress.extendsArena ok.ready progress.ready⟩
  exact (norm_hit progress.ready (aliases free hit)).trans (norm_hit progress.ready target).symm

theorem union_total (ok : Active g.nodes s)
    (lhs : g.nodes[g.left.index]? = some (.infer v.index))
    (rhs : g.nodes[g.right.index]? = some (.infer w.index))
    (left : Free s.arena v v k) (right : Free s.arena w w h) :
    Completes g s m g.holds (perform go g s m (.union v w)) := by
  have progress := ok.union left right
  have spec := Arena.union_correct ok.ready ok.ranked left right
  rw [perform]
  generalize s.arena.unionVars v w = result at progress spec ⊢
  obtain ⟨answer, after⟩ := result
  refine ⟨_, rfl, progress, ?_⟩
  intro success prior
  change answer = .ok () at success
  subst answer
  obtain ⟨t, aliases⟩ := Merged.common spec
  refine ⟨Fits.of_eq ?_, prior.later progress.extendsArena ok.ready progress.ready⟩
  exact (norm_hit progress.ready (aliases (.inl rfl) left lhs)).trans
    (norm_hit progress.ready (aliases (.inr rfl) right rhs)).symm

theorem perform_total (ih : Total go n) (ok : Active g.nodes s)
    (planOk : Supported s.arena g n op) : Completes g s m g.holds (perform go g s m op) := by
  cases planOk with
  | done fits => exact .accept ok (fun _ => fits)
  | mismatch | hint => exact .reject ok _
  | union lhs rhs left right => exact union_total ok lhs rhs left right
  | bindLeft hit free =>
    exact (bind_total (g := g) (y := strip g.nodes g.right g.rel) ok hit free).weaken fun h =>
      (strip_fits h).1
  | bindRight hit free =>
    exact (bind_total (g := g) (y := g.left) ok hit free).weaken fun h => Fits.of_eq h.symm
  | @borrow u read hit room =>
    have inner := ih (g := g.atPair ⟨u, g.right⟩ .exact) (m := m) ok room
    apply Completes.weaken (claim := (g.atPair ⟨u, g.right⟩ .exact).holds) inner
    intro a checked
    unfold Goal.holds
    rw [read]
    exact .left hit (Agrees.read_exact checked rfl)
  | @peelBoth u v read lhs rhs room =>
    have inner := ih (g := g.atPair ⟨u, v⟩ .read) (m := m) ok room
    apply Completes.weaken (claim := (g.atPair ⟨u, v⟩ .read).holds) inner
    intro a checked
    unfold Goal.holds
    rw [read]
    exact .left lhs (.right rhs checked)
  | @peelRight u read hit room =>
    have inner := ih (g := g.atPair ⟨g.left, u⟩ .read) (m := m) ok room
    apply Completes.weaken (claim := (g.atPair ⟨g.left, u⟩ .read).holds) inner
    intro a checked
    unfold Goal.holds
    rw [read]
    exact .right hit checked
  | concrete lhs rhs lc rc room => exact heads_total ih ok lhs rhs lc rc room

/-- Totality and soundness together. No arity bound, limit on the
number of comparisons, freshness assumption on the mark, or validity
assumption on the initial cache is needed for termination. -/
theorem total (depth : Nat) : Total (solve depth) depth := by
  induction depth with
  | zero =>
    intro g s m ok room
    exact False.elim (Nat.not_lt_zero _ room.pos)
  | succ n ih =>
    intro g s m ok room
    simp only [solve, ok.resolve g]
    obtain ⟨out, ran, progress, proved⟩ :=
      perform_total (g := normalized s.arena g) (m := m) ih ok (supported ok room)
    refine ⟨out, ran, progress, ?_⟩
    intro success prior
    obtain ⟨fits, kept⟩ := proved success prior
    refine ⟨?_, kept⟩
    simpa only [Goal.holds, Fits, normalized, Goal.atPair,
      progress.extendsArena.renormalize ok.ready progress.ready] using fits

/-- A uniform depth for every acyclic arena with this many body nodes. -/
def budget (nodes : List Ty) : Nat := 2 * nodes.length + 1

theorem sufficient (ok : Active g.nodes s) (enough : budget g.nodes ≤ n) :
    Completes g s m g.holds (solve n s m g) :=
  total n ok (.start _ _ _ enough)

end Blood.Compiler.Infer.Unify
