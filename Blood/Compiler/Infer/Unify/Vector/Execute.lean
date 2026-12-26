import Blood.Compiler.Infer.Unify.Vector.Walk

namespace Blood.Compiler.Infer.Unify.Vector
open Occurs (State)
open Prove.Source.Typed.Control (Fallible)

/-- Environment in the formal parameter order of infer_unify_list. -/
def listEnv (g : Goal) (rel : Types.Rel) (xs ys : List Nat) (s : State) (m : Memo) : Env listArgs :=
  (s, g.nodes, g.sigs, m, xs, ys, rel, ())

/-- Environment in the formal parameter order of infer_unify_params. -/
def paramEnv (g : Goal) (ps qs : Params) (s : State) (m : Memo) : Env paramArgs :=
  (s, g.nodes, g.sigs, m, ps, qs, ())

variable (lib : Step.Library) (g : Goal) (rel : Types.Rel)
  {s : State} {m : Memo} {xs ys : List Nat} {ps qs : Params} {i : Nat} {p : Pair}

theorem list_step (hit : (items xs ys)[i]? = some p) (s : State) (m : Memo) :
    atIndex lib listBody i (listEnv g rel xs ys s m) =
      encode (listEnv g rel xs ys) (lib.compare .child s m (g.atPair p rel)) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := List.getElem?_zipWith_eq_some.mp hit
  have effect : (Step.runtime lib).act listCall (i, listEnv g rel xs ys s m) = (do
    let left ← xs[i]?.map TypeId.mk
    let right ← ys[i]?.map TypeId.mk
    let out ← lib.compare .child s m (g.atPair ⟨left, right⟩ rel)
    return (out.answer, i, listEnv g rel xs ys out.state out.memo)) := rfl
  rw [atIndex, listBody, Fallible.run, effect, hx, hy]
  dsimp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
  cases lib.compare .child s m (g.atPair ⟨⟨x⟩, ⟨y⟩⟩ rel) with
  | none => rfl
  | some out =>
    obtain ⟨answer, _, _⟩ := out
    cases answer <;> rfl

theorem param_step (hit : (parameters ps qs)[i]? = some p) (s : State) (m : Memo) :
    atIndex lib paramBody i (paramEnv g ps qs s m) =
      encode (paramEnv g ps qs) (lib.compare .child s m (g.atPair p .exact)) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := List.getElem?_zipWith_eq_some.mp hit
  have effect : (Step.runtime lib).act paramCall (i, paramEnv g ps qs s m) = (do
    let left ← (do let q ← ps[i]?; some (TypeId.mk q.2))
    let right ← (do let q ← qs[i]?; some (TypeId.mk q.2))
    let out ← lib.compare .child s m (g.atPair ⟨left, right⟩ .exact)
    return (out.answer, i, paramEnv g ps qs out.state out.memo)) := rfl
  rw [atIndex, paramBody, Fallible.run, effect, hx, hy]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  cases lib.compare .child s m (g.atPair ⟨⟨x.2⟩, ⟨y.2⟩⟩ .exact) with
  | none => rfl
  | some out =>
    obtain ⟨answer, _, _⟩ := out
    cases answer <;> rfl

/-- A caller can provide a longer right-hand side. The checked source
always uses exactly the length of the left-hand vector. -/
theorem list_run (enough : xs.length ≤ ys.length) :
    list.run (Step.runtime lib) 0 (listEnv g rel xs ys s m) =
      encode (listEnv g rel xs ys) (siblings (lib.compare .child) g rel (items xs ys) s m) := by
  have length : (items xs ys).length = xs.length := by simp [items, Nat.min_eq_left enough]
  have walk := iterate (s := s) (m := m) (pairs := items xs ys) (g := g) (lib := lib)
    (rel := rel) listBody (listEnv g rel xs ys) (list_step lib g rel)
  rw [length] at walk
  exact walk

theorem params_run (enough : ps.length ≤ qs.length) :
    params.run (Step.runtime lib) 0 (paramEnv g ps qs s m) =
      encode (paramEnv g ps qs) (siblings (lib.compare .child) g .exact (parameters ps qs) s m) := by
  have length : (parameters ps qs).length = ps.length := by simp [parameters, Nat.min_eq_left enough]
  have walk := iterate (s := s) (m := m) (pairs := parameters ps qs) (g := g) (lib := lib)
    (rel := .exact) paramBody (paramEnv g ps qs) (param_step lib g)
  rw [length] at walk
  exact walk

end Blood.Compiler.Infer.Unify.Vector
