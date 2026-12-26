import Blood.Compiler.Infer.Unify.Step.Link
import Tests.Infer.Unify.Concrete
import Tests.Infer.Bind.Linked

namespace Blood.Compiler.Infer.Tests
open Unify
open Occurs (State)

namespace Primitives

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

/-- The diagnostic procedure can be replaced independently of the
unifier. It sees the same inference table and creates a private cache. -/
abbrev Probe := State → List Ty → Signatures → TypeId → TypeId → Option (Bool × State)

/-- Only this observable answer of a diagnostic search is required. -/
def Correct (probe : Probe) : Prop :=
  ∀ {ns : List Ty} {s : State}, Active ns s → Limits ns s.arena → ∀ sigs l r,
    probe s ns sigs l r =
      some ((Hint.probe s.arena ns.length .fresh ⟨ns, sigs, l, r, .read⟩).isSome, s)

/-- Checked imports. Only the arena component is passed to the
lower-level resolution and union programs. -/
def library (probe : Probe) (go : Go) : Step.Library :=
  { structural go with
    resolve := fun s ns t => (resolve s.arena ns t).map fun (x, a) => (x, ⟨a, s.scratch⟩)
    union := fun s v w => (unionVars s.arena v w).map s.liftArena
    bind := bindVar
    sameRead := probe }

private theorem inside {a : Arena} {v : Var} {k : Constraint} (free : Free a v v k) :
    v.index < a.table.rows.slots.length := by
  obtain ⟨_, _, path, _⟩ := free
  exact path.valid

variable {probe : Probe} {s : State} {g : Goal} {out : Response} {depth : Nat}

theorem linked (correct : Correct probe) (go : Go) : Step.Linked (library probe go) go where
  resolve := by
    intro ns s ok room t
    simp only [library, resolve_eq s.arena ns t room.room.hops, Option.map_some,
      (s.arena.resolve_preserves ns t).marked ok.marked, norm]
  union := by
    intro ns s v w k h ok room left right
    have safe := Rule.safe_lookups ok.ready ok.ranked (inside left) (inside right)
    simp only [library, union_eq (room.space left) safe, Option.map_some]
  bind := fun ok room free => bind_eq (room.solver ok free) (inside free)
  hint := fun ok room => correct ok room
  spend := by rw [library, structural_eq]
  compare := by rw [library, structural_eq]

/-- Equal at every depth, including fuel exhaustion and short-circuiting. -/
theorem recursive (correct : Correct probe) (depth : Nat) :
    Step.Matches (recurse (library probe) depth) depth := by
  induction depth with
  | zero => intro s g m _ _; rfl
  | succ n ih =>
    rw [recurse, checkedStep_eq]
    exact (linked correct _).step ih

/-- Only the call at the newly opened mark matters to the wrapper. -/
theorem transaction_eq (correct : Correct probe) (ok : Sound g.nodes s)
    (limits : Limits g.nodes s.arena) (clean : s.arena.table.Clean)
    (room : s.arena.table.marks.length + 1 < 2^64) (n : Nat) :
    unify (recurse (library probe) n) s g = Unify.transaction (solve n) s g := by
  have same := recursive correct n (g := g) (m := .fresh) ok.enter limits.enter
  have logged : Journaled (recurse (library probe) n) s g := by
    intro result ran
    rw [same] at ran
    exact journaled n s g ran
  rw [unify_eq clean room logged]
  unfold Unify.transaction
  rw [same]

theorem total (correct : Correct probe) (ok : Sound g.nodes s) (limits : Limits g.nodes s.arena)
    (clean : s.arena.table.Clean) (room : s.arena.table.marks.length + 1 < 2^64)
    (enough : budget g.nodes ≤ depth) :
    ∃ response, unify (recurse (library probe) depth) s g = some response ∧ Outcome s g response := by
  rw [transaction_eq correct ok limits clean room]
  exact transaction_total ok enough

theorem outcome (correct : Correct probe) (ok : Sound g.nodes s) (limits : Limits g.nodes s.arena)
    (clean : s.arena.table.Clean) (room : s.arena.table.marks.length + 1 < 2^64)
    (ran : unify (recurse (library probe) depth) s g = some out) : Outcome s g out := by
  rw [transaction_eq correct ok limits clean room] at ran
  exact transaction_correct ok ran

/-- The native transactions supply the initial budgets as well as
the hypotheses about ranks, paths, normalized types and acyclicity. -/
theorem native (correct : Correct probe) {x : Unify.Sample} (member : x ∈ Fixtures.equations) :
    unify (recurse (library probe) 16) x.before x.goal = some x.expected ∧
    Outcome x.before x.goal x.expected := by
  obtain ⟨ok, limits, clean, room⟩ := sample_conditions member
  rw [transaction_eq correct ok limits clean room, ← unify_eq clean room (journaled 16 _ _)]
  exact ⟨native_unification member, native_outcome member⟩

end Primitives
end Blood.Compiler.Infer.Tests
