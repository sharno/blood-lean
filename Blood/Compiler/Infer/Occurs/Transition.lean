import Blood.Compiler.Infer.Occurs.Queue
import Blood.Compiler.Infer.Occurs.Machine

namespace Blood.Compiler.Infer

theorem Ready.resolve_equiv {nodes : List Ty} {a : Arena} (valid : Ready nodes a) (t : TypeId) :
    Equivalent a (a.resolve nodes t).2 := by
  by_cases small : t.index < nodes.length
  · exact (valid.idempotent small).2.1
  · rw [Arena.resolve_missing _ (Nat.le_of_not_gt small)]
    exact .refl _

theorem Ready.lookup_equiv {nodes : List Ty} {a : Arena} (valid : Ready nodes a)
    {v : Var} (small : v.index < a.table.rows.slots.length) : Equivalent a (a.lookup v).2 := by
  obtain ⟨_, _, path⟩ := valid.forest v small
  exact Arena.lookup_equiv path

namespace Occurs

/-- The precise functional answer with the postconditions needed by
both callers and later searches reusing the same storage. -/
structure Answer (g : Graph) (first : TypeId) (result : Bool) (post : State) : Prop where
  /-- Only path compression effects on the inference arena. -/
  same : Equivalent g.base post.arena
  /-- Stamps can be safely reused at the next generation. -/
  valid : post.scratch.Valid
  /-- An exact graph reachability test. -/
  iff_contains : result = true ↔ g.Contains first

/-- A completed visit either found a real occurrence or advanced the
invariant to the next cursor. -/
def Progress (g : Graph) (first : TypeId) (i : Nat) : Step × State → Prop
  | (.found, post) => Answer g first true post ∧ post.scratch.work.length ≤ g.capacity
  | (.advance, post) => Equivalent g.base post.arena ∧ Queue g first (i+1) post.scratch

variable {g : Graph} {first t : TypeId} {s : Scratch} {a : Arena} {i : Nat} {row : Ty}

/-- Finding a variable in the current resolved row observes exactly
the old representative, regardless of prior compressions. -/
theorem lookup_row (valid : Ready g.nodes g.base) (same : Equivalent g.base a)
    {k : Nat} (hit : g.nodes[k]? = some row) {v : Var} (var : variableOf row = some v) :
    (a.lookup v).1 = (g.base.lookup v).1 ∧ Equivalent g.base (a.lookup v).2 ∧
    g.matchesAt k = decide ((g.base.lookup v).1 = g.needle) ∧ g.children k = [] := by
  obtain rfl := variableOf_iff.mp var
  have hv := valid.variables hit
  have hv' : v.index < a.table.rows.slots.length := by rw [same.count]; exact hv
  refine ⟨same.lookup valid v hv, same.trans ((valid.equivalent same).lookup_equiv hv'), ?_, ?_⟩
  · rw [Graph.matchesAt, hit, Option.bind_some, var]
  · rw [Graph.children, hit]
    rfl

theorem expand (valid : Ready g.nodes g.base) (same : Equivalent g.base a)
    (q : Queue g first i s) (current : s.work[i]? = some t)
    (hit : g.nodes[g.key t]? = some row) (new : s.visited (g.key t) = false) :
    Progress g first i (State.expand ⟨a, s.mark (g.key t)⟩ g.needle row) := by
  have small := (List.getElem?_eq_some_iff.mp hit).choose
  rw [State.expand]
  cases var : variableOf row with
  | none =>
    have miss : g.matchesAt (g.key t) = false := by
      rw [Graph.matchesAt, hit, Option.bind_some, var]
    have progress := q.extend current small new miss
    rw [Graph.children, hit] at progress
    exact ⟨same, progress⟩
  | some v =>
    obtain ⟨eq, kept, check, empty⟩ := lookup_row valid same hit var
    dsimp only
    rw [eq]
    split
    · rename_i found
      have yes := q.hit current (by rw [check, found]; simp)
      exact ⟨⟨kept, q.valid.mark _, iff_of_true rfl yes⟩, q.bounded⟩
    · rename_i other
      have progress := q.extend current small new (by simp [check, other])
      rw [empty, Scratch.enqueue, List.append_nil] at progress
      exact ⟨kept, progress⟩

theorem visit (valid : Ready g.nodes g.base) (same : Equivalent g.base a)
    (q : Queue g first i s) (current : s.work[i]? = some t) :
    Progress g first i (State.visit ⟨a, s⟩ g.nodes g.needle (g.key t)) := by
  rw [State.visit]
  cases hit : g.nodes[g.key t]? with
  | none =>
    have outside := List.getElem?_eq_none_iff.mp hit
    exact ⟨same, q.skip current (fun h => False.elim (Nat.not_lt.mpr outside h))⟩
  | some row =>
    dsimp only
    split
    · rename_i known
      exact ⟨same, q.skip current (fun _ => known)⟩
    · rename_i unseen
      exact expand valid same q current hit (Bool.eq_false_iff.mpr unseen)

theorem step (valid : Ready g.nodes g.base) (same : Equivalent g.base a)
    (q : Queue g first i s) (current : s.work[i]? = some t) :
    Progress g first i (State.step ⟨a, s⟩ g.nodes g.needle t) := by
  simp only [State.step, State.resolve, same.resolve valid]
  exact visit valid (same.trans ((valid.equivalent same).resolve_equiv t)) q current

end Occurs
end Blood.Compiler.Infer
