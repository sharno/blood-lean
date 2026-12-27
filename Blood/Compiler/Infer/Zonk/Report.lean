import Blood.Compiler.Infer.Zonk.Live

namespace Blood.Compiler.Infer.Zonk
open Fresh.Source (Unsupported Interner)
open Unify (norm norm_fixed Growth History)
open Fresh (Scoped RefersTo Aligned)

variable {ι : Type} {c : Context ι} {s p t : State ι}
  {x y z r : TypeId} {row other : Ty} {stack : List Nat} {i n : Nat} {o : Origin} {v : Var}
  {slot : Slot}

/-- Evidence of a real, reachable interning refusal. Resource or
layout failures are not an arbitrary escape from the specification. -/
structure Refused (c : Context ι) (s : State ι) (e : Unsupported) : Prop where
  /-- The attempted row still has a reserved original key. -/
  room : s.nodes.length < 2 * c.nodes.length
  /-- The failed request produces exactly the remaining cache. -/
  request : ∃ ix row, c.provider.valid s.nodes ix ∧ variableOf row = none ∧ RefersTo s.nodes row ∧
    c.provider.emit s.nodes ix row = some (.error e, s.nodes, s.index)

/-- One generation remains usable on success or an unresolved class.
A propagated signature error aborts the batch and may leave active
slots. Even then the next generation can safely start. -/
inductive Report {α : Type} (c : Context ι) (stack : List Nat)
    (success : List Ty → α → Prop) (blocked : Var → Prop) : Except Error α → State ι → Prop where
  /-- The answer is justified in the final vector. -/
  | ok {s : State ι} {out : α} (live : Live c stack s) (proof : success s.nodes out) :
      Report c stack success blocked (.ok out) s
  /-- Cache hits must reproduce the original variable and origin. -/
  | unresolved {s : State ι} {v : Var} {o : Origin} (live : Live c stack s)
      (first : blocked v) (origin : c.arena.origins[v.index]? = some o) :
      Report c stack success blocked (.error (.unresolved v o)) s
  /-- No later lookup can use the aborted generation. -/
  | refused {s : State ι} {e : Unsupported} (safe : Safe c s) (cause : Refused c s e) :
      Report c stack success blocked (.error (.unsupported e)) s

/-- Total execution includes the changes made before a propagated error. -/
def Returns {α : Type} (c : Context ι) (stack : List Nat) (s : State ι)
    (success : List Ty → α → Prop) (blocked : Var → Prop) (run : Option (Result ι α)) : Prop :=
  ∃ out p, run = some (out, p) ∧ Change s p ∧ Report c stack success blocked out p

/-- Finalization of one input. -/
abbrev Closes (c : Context ι) (stack : List Nat) (s : State ι) (x : TypeId)
    (run : Option (Result ι TypeId)) : Prop :=
  Returns c stack s (fun ns y => Image c.nodes c.arena ns x y) (Blocked c.nodes c.arena x) run

/-- A single traversal may spend one depth unit per original ancestor. -/
def Correct (c : Context ι) (depth : Nat) (go : Go ι) : Prop :=
  ∀ {s : State ι} {x : TypeId} {stack : List Nat}, Live c stack s →
    x.index < c.nodes.length → History c.nodes c.arena x stack →
    c.nodes.length < depth + stack.length → Closes c stack s x (go s x)

theorem Report.safe {α : Type} {yes : List Ty → α → Prop} {no : Var → Prop}
    {out : Except Error α} (report : Report c stack yes no out p) : Safe c p := by
  cases report with
  | ok live | unresolved live => exact live.toSafe
  | refused safe => exact safe

theorem Report.bound {α : Type} {yes : List Ty → α → Prop} {no : Var → Prop}
    {out : Except Error α} (report : Report c stack yes no out p) :
    p.nodes.length ≤ 2 * c.nodes.length := by
  cases report with
  | ok live | unresolved live =>
    exact Nat.le_trans (Nat.le_add_right _ _) live.limit
  | refused _ cause => exact Nat.le_of_lt cause.room

theorem Returns.prior {α : Type} {yes : List Ty → α → Prop} {no : Var → Prop}
    {run : Option (Result ι α)} (change : Change s p)
    (result : Returns c stack p yes no run) : Returns c stack s yes no run := by
  obtain ⟨answer, post, ran, more, report⟩ := result
  exact ⟨answer, post, ran, change.trans more, report⟩

theorem Closes.alias {run : Option (Result ι TypeId)} (result : Closes c stack s r run)
    (same : norm c.nodes c.arena x = norm c.nodes c.arena r) : Closes c stack s x run := by
  obtain ⟨answer, p, ran, change, report⟩ := result
  refine ⟨answer, p, ran, change, ?_⟩
  cases report with
  | ok live image => exact .ok live (image.at_head same)
  | unresolved live bad origin => exact .unresolved live (bad.at_head same) origin
  | refused safe cause => exact .refused safe cause

end Blood.Compiler.Infer.Zonk
