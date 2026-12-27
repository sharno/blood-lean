import Blood.Compiler.Infer.Unify.Dispatch

namespace Blood.Compiler.Infer.Unify
open Occurs (State)
open Types (Rel)

/-- The obligation for the original pair, interpreted after all writes. -/
def Goal.holds (g : Goal) (a : Arena) : Prop := Fits g.nodes g.sigs a g.rel g.left g.right

/-- Every sibling must hold in the same final arena. -/
def Goal.all (g : Goal) (rel : Rel) (xs : List Pair) (a : Arena) : Prop :=
  ∀ p ∈ xs, (g.atPair p rel).holds a

/-- No exhaustion and preservation on both paths. Correctness upon
success only requires the *input* cache to contain true statements.
An error can discard its private cache unconditionally. -/
def Completes (g : Goal) (s : State) (m : Memo) (claim : Arena → Prop) (run : Option Result) : Prop :=
  ∃ out, run = some out ∧ Progress g.nodes s out.state ∧
    (out.answer = .ok () → Certified g.nodes g.sigs s.arena m →
      claim out.state.arena ∧ Certified g.nodes g.sigs out.state.arena out.memo)

/-- Recursive hypothesis shared by single-child calls and sibling lists. -/
def Total (go : Go) (depth : Nat) : Prop :=
  ∀ {g : Goal} {s : State} {m : Memo}, Active g.nodes s → Enough g.nodes s.arena g.pair depth →
    Completes g s m g.holds (go s m g)

variable {g : Goal} {s : State} {m : Memo} {n : Nat} {go : Go} {l r : Ty}
  {p : Pair} {rel : Rel} {xs : List Pair} {claim : Arena → Prop} {run : Option Result}

theorem Completes.weaken {other : Arena → Prop} (done : Completes g s m claim run)
    (imp : ∀ {a}, claim a → other a) : Completes g s m other run := by
  obtain ⟨out, ran, progress, prove⟩ := done
  exact ⟨out, ran, progress, fun success prior => (prove success prior).imp_left imp⟩

theorem Completes.reject (ok : Active g.nodes s) (e : UnifyErr) :
    Completes g s m claim (some ⟨.error e, s, m⟩) :=
  ⟨_, rfl, .refl ok, by intro impossible; cases impossible⟩

theorem Completes.accept (ok : Active g.nodes s) (valid : Certified g.nodes g.sigs s.arena m →
    claim s.arena) : Completes g s m claim (some ⟨.ok (), s, m⟩) :=
  ⟨_, rfl, .refl ok, fun _ facts => ⟨valid facts, facts⟩⟩

/-- An extension after the first child preserves that child's solution,
even if later children refine a variable that appeared in it. -/
theorem siblings_total (ih : Total go n) (ok : Active g.nodes s)
    (room : ∀ p ∈ xs, Enough g.nodes s.arena p n) :
    Completes g s m (g.all rel xs) (siblings go g rel xs s m) := by
  induction xs generalizing s m with
  | nil => exact .accept ok (by simp [Goal.all])
  | cons p ps tail =>
    obtain ⟨one, ran, first, proves⟩ := ih (g := g.atPair p rel) (m := m) ok
      (room p (.head _))
    rw [siblings, ran]
    cases ans : one.answer with
    | error e =>
      refine ⟨one, by simp [ans], first, ?_⟩
      intro success
      rw [ans] at success
      cases success
    | ok _ =>
      have more : ∀ q ∈ ps, Enough g.nodes one.state.arena q n :=
        fun q h => (room q (.tail _ h)).later first.extendsArena ok.ready first.ready
      obtain ⟨out, rest, later, proved⟩ := tail (m := one.memo) first.toActive more
      refine ⟨out, by simpa [ans] using rest, first.trans later, ?_⟩
      intro success facts
      obtain ⟨head, kept⟩ := proves ans facts
      obtain ⟨others, final⟩ := proved success kept
      refine ⟨?_, final⟩
      intro q h
      rcases List.mem_cons.mp h with rfl | mem
      · exact Fits.later head later.extendsArena first.ready later.ready
      · exact others q mem

theorem children_total (ih : Total go n) (ok : Active g.nodes s)
    (lhs : g.nodes[g.left.index]? = some l) (rhs : g.nodes[g.right.index]? = some r)
    (lc : variableOf l = none) (rc : variableOf r = none)
    (room : ∀ p ∈ children l r, Enough g.nodes s.arena p n) :
    Completes g s m g.holds (compareChildren go g s m l r) := by
  unfold compareChildren
  split
  · exact .reject ok _
  · next xs yes =>
    obtain ⟨label, size, rfl⟩ := decompose_iff.mp yes
    apply Completes.weaken (siblings_total ih ok room)
    intro a all
    unfold Goal.holds Fits
    rw [norm_fixed ⟨_, lhs, lc⟩, norm_fixed ⟨_, rhs, rc⟩]
    exact .shape lhs rhs lc rc label size all

theorem Memo.direct {next : Memo} (h : m.visit p rel = .direct next) :
    next.solved = m.solved := by
  cases rel <;> cases left : m.remaining <;> simp [visit, spend, left] at h
  all_goals first | subst next; rfl | split at h <;> contradiction

theorem Memo.record (h : m.visit p rel = .record) : rel = .exact := by
  cases rel <;> first | rfl | contradiction

/-- The cache can avoid descent only for the same exact pair. Its
insertion is justified by the successful postcondition, after recursion. -/
theorem heads_total (ih : Total go n) (ok : Active g.nodes s)
    (lhs : g.nodes[g.left.index]? = some l) (rhs : g.nodes[g.right.index]? = some r)
    (lc : variableOf l = none) (rc : variableOf r = none)
    (room : ∀ p ∈ children l r, Enough g.nodes s.arena p n) :
    Completes g s m g.holds (compareHeads go g s m l r) := by
  unfold compareHeads
  split
  · next hit =>
    obtain ⟨rel, _, mem⟩ := (Memo.hit_iff ..).mp hit
    apply Completes.accept ok
    intro prior
    unfold Goal.holds
    rw [rel]
    exact prior _ mem
  · next next direct =>
    obtain ⟨out, ran, progress, solved⟩ :=
      children_total (m := next) ih ok lhs rhs lc rc room
    refine ⟨out, ran, progress, fun success prior => solved success ?_⟩
    simpa only [Certified, Memo.direct direct] using prior
  · next record =>
    obtain ⟨out, ran, progress, solved⟩ :=
      children_total (m := m) ih ok lhs rhs lc rc room
    rw [ran, Option.map_some]
    refine ⟨_, rfl, by rw [Result.remember_state]; exact progress, ?_⟩
    cases ans : out.answer with
    | error err => simp [Result.remember, ans]
    | ok u =>
      intro _ prior
      obtain ⟨proof, final⟩ := solved ans prior
      have eq := Memo.record record
      simp only [Result.remember, ans]
      refine ⟨proof, final.insert ?_⟩
      rw [← eq]
      exact proof

end Blood.Compiler.Infer.Unify
