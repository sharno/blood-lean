import Blood.Compiler.Infer.Unify.Probe.Execute

namespace Blood.Compiler.Infer.Unify.Probe
open Occurs (State)

/-- Execution always returns the original receiver. On success the
cache agrees exactly. On failure no caller may inspect it again. -/
inductive Corresponds (s : State) : Option Answer → Option Memo → Prop where
  /-- The next sibling sees exactly this cache. -/
  | yes (m : Memo) : Corresponds s (some (true, s, m)) (some m)
  /-- A failed child may have consumed allowance or solved other pairs. -/
  | no (m : Memo) : Corresponds s (some (false, s, m)) none

/-- A child comparison is available for any pair, including missing
IDs, and for any incoming cache. -/
def Correct (child : Check) (s : State) (ns : List Ty) (n : Nat) : Prop :=
  ∀ sigs m l r, Corresponds s (child s ns sigs m l r n)
    (Hint.probe s.arena n m ⟨ns, sigs, l, r, .read⟩)

variable {child : Check} {s : State} {ns : List Ty} {n : Nat} {lib : Library}
  {g : Goal} {run : Option Answer} {result : Option Memo}

/-- The only observable part at the outer call site. -/
theorem Corresponds.outer (eq : Corresponds s run result) :
    (run.map fun (ok, post, _) => (ok, post)) = some (result.isSome, s) := by
  cases eq <;> rfl

/-- A failed cache is discarded immediately. -/
private theorem next (eq : Corresponds s run result) {call : State → Memo → Option Answer}
    {model : Memo → Option Memo} (step : ∀ m, Corresponds s (call s m) (model m)) :
    Corresponds s (do
        let (yes, post, used) ← run
        if yes then call post used else return (false, post, used))
      (result.bind model) := by
  cases eq with
  | yes m => exact step m
  | no m => exact .no m

/-- Walk the two lists together without reducing a call at an unknown
depth. The child hypothesis is the only recursive assumption. -/
theorem Correct.scan (ih : Correct child s g.nodes n) (ps : List Pair) (m : Memo) :
    Corresponds s (Probe.scan child g.nodes g.sigs n ps s m)
      (ps.foldlM (fun next p => Hint.probe s.arena n next (g.atPair p .read)) m) := by
  induction ps generalizing m with
  | nil => exact .yes _
  | cons p ps tail =>
    rw [Probe.scan, List.foldlM_cons]
    exact next (call := Probe.scan child g.nodes g.sigs n ps)
      (ih g.sigs m p.left p.right) tail

theorem Correct.job (ih : Correct lib.child s g.nodes n) (vector : lib.list = all lib.child)
    (job : Job) (m : Memo) :
    Corresponds s (perform lib g n s m job) (do
      let pairs ← job.pairs
      pairs.foldlM (fun next p => Hint.probe s.arena n next (g.atPair p .read)) m) := by
  cases job with
  | answer yes =>
    cases yes with
    | true => exact .yes _
    | false => exact .no _
  | child p =>
    simp only [Job.pairs, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons,
      List.foldlM_nil, bind_pure]
    exact ih g.sigs m p.left p.right
  | vector xs ys =>
    rw [perform, vector, all, Job.pairs]
    split
    · exact ih.scan (g := g) _ _
    · exact .no _

/-- Insertion runs after comparison. A failed comparison leaves its
private cache alone even when the charge requested an insertion. -/
private theorem record (eq : Corresponds s run result) (use : Bool) (p : Pair) :
    Corresponds s (do
        let (same, post, used) ← run
        return (same, post, if use && same then used.remember p else used))
      (if use then do return (← result).remember p else result) := by
  cases eq with
  | yes m =>
    cases use with
    | true => exact .yes (m.remember p)
    | false => exact .yes m
  | no m => cases use <;> exact .no m

/-- Match the source allowance and insertion order with the three
possible model visits. The success case reuses the precise child cache. -/
theorem Correct.cached {f : Frame} (ih : Correct lib.child s f.goal.nodes f.below)
    (vector : lib.list = all lib.child) (a b : Ty) (m : Memo) :
    Corresponds s (Probe.cached lib f a b m.spend.1 s m.spend.2)
      (let descend := fun cache => do
        let pairs ← Hint.inspect f.goal.sigs a b
        pairs.foldlM (fun next p => Hint.probe s.arena f.below next (f.goal.atPair p .read)) cache
       match m.visit f.pair .exact with
       | .hit => some m
       | .direct used => descend used
       | .record => do return (← descend m).remember f.pair) := by
  have step := ih.job (g := f.goal) vector (choose f.goal.sigs a b)
  rw [pairs_eq] at step
  obtain ⟨count, solved⟩ := m
  cases count with
  | zero =>
    by_cases known : f.pair ∈ solved
    · simp only [Probe.cached, Memo.spend, Memo.visit, known, ↓reduceIte]
      exact .yes _
    · simp only [Probe.cached, Memo.spend, Memo.visit, Bool.true_and, known, ↓reduceIte]
      exact record (step ⟨0, solved⟩) true f.pair
  | succ n => exact record (step ⟨n, solved⟩) false f.pair

/-- One scalar step. No acyclicity hypothesis is needed because the
explicit budget rejects a path that keeps visiting unresolved pairs. -/
theorem Correct.succ (ih : Correct lib.child s g.nodes n)
    (vector : lib.list = all lib.child)
    (heads : ∀ t, lookup lib s g.nodes t = some (Hint.head s.arena g.nodes t, s))
    (charge : ∀ m, lib.spend m = some m.spend) (m : Memo) :
    Corresponds s (Probe.run lib g s m (n+1)) (Hint.probe s.arena (n+1) m g) := by
  let l := Hint.head s.arena g.nodes g.left
  let r := Hint.head s.arena g.nodes g.right
  let f : Frame := ⟨g, n, ⟨l, r⟩⟩
  simp only [Probe.run, heads, Option.bind_eq_bind, Option.bind_some, Hint.probe, checkRows]
  by_cases same : l = r
  · dsimp [l, r] at same
    rw [ite_eq_left same, ite_eq_left same]
    exact .yes m
  dsimp [l, r] at same
  rw [ite_eq_right same, ite_eq_right same]
  cases g.nodes[(Hint.head s.arena g.nodes g.left).index]? with
  | none => exact .no m
  | some a =>
    cases g.nodes[(Hint.head s.arena g.nodes g.right).index]? with
    | none => exact .no m
    | some b =>
      simp only [Option.bind_some, loaded, charge]
      split
      · exact .yes m
      · exact Correct.cached (f := f) ih vector a b m

end Blood.Compiler.Infer.Unify.Probe
