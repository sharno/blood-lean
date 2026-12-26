import Blood.Compiler.Infer.Unify.Order
import Blood.Compiler.Infer.Unify.Limits
import Tests.Infer.Unify.Cross

namespace Blood.Compiler.Infer.Tests
open Occurs (State)
open Unify

variable {s : State} {g : Goal} {depth : Nat} {out : Response}

/-- The parsed top-level routine, instantiated with the recursive model,
has a sufficient depth computable from the body alone. -/
theorem unify_total (ok : Sound g.nodes s) (clean : s.arena.table.Clean)
    (room : s.arena.table.marks.length + 1 < 2^64) (enough : budget g.nodes ≤ depth) :
    ∃ answer, unify (solve depth) s g = some answer ∧ Outcome s g answer := by
  rw [unify_eq clean room (journaled depth s g)]
  exact transaction_total ok enough

/-- A short run also gives the full contract if it produced an answer. -/
theorem unify_correct (ok : Sound g.nodes s) (clean : s.arena.table.Clean)
    (room : s.arena.table.marks.length + 1 < 2^64)
    (ran : unify (solve depth) s g = some out) : Outcome s g out := by
  rw [unify_eq clean room (journaled depth s g)] at ran
  exact transaction_correct ok ran

/-- These native samples bind variables only to leaves on entry. The
numbering is a candidate, checked independently against all edges. -/
private def level (nodes : List Ty) (i : Nat) : Nat :=
  match nodes[i]? with
  | none => 0
  | some row =>
    match variableOf row with
    | some _ => 1
    | none => if row.children.isEmpty then 0 else i + 2

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem inputs_ordered : Fixtures.equations.all
    (fun x => checksOrder x.nodes x.before.arena (level x.nodes)) = true := by decide +kernel

theorem samples_fit : Fixtures.equations.all (fun x => decide (trailBound x.before.arena < 2^64)) =
    true := by decide +kernel

/-- Check every input hypothesis once for the native transactions. -/
theorem sample_conditions {x : Unify.Sample} (member : x ∈ Fixtures.equations) :
    Sound x.goal.nodes x.before ∧ Limits x.goal.nodes x.before.arena ∧
    x.before.arena.table.Clean ∧ x.before.arena.table.marks.length + 1 < 2^64 := by
  have verified := List.all_eq_true.mp equations_checked x member
  have valid := (replay_unification x verified).2
  have wf := ordered (List.all_eq_true.mp inputs_ordered x member)
  simp only [Unify.Sample.agrees, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_iff, decide_eq_true_eq] at verified
  obtain ⟨⟨⟨_, clean⟩, room⟩, _⟩ := verified
  exact ⟨⟨valid.ready, valid.ranked, valid.stamps, wf⟩,
    ⟨valid.room, of_decide_eq_true (List.all_eq_true.mp samples_fit x member)⟩,
    (fun empty => by simpa [empty] using clean), room⟩

/-- The semantic guarantee applies to the externally observed response,
including all fields of the native state. No unchecked graph hypotheses. -/
theorem native_outcome {x : Unify.Sample} (member : x ∈ Fixtures.equations) :
    Outcome x.before x.goal x.expected := by
  obtain ⟨ok, _, clean, room⟩ := sample_conditions member
  exact unify_correct ok clean room (native_unification member)

/-- The assignments observed in this shared, memoized comparison
satisfy the original exact equation in the final arena. -/
theorem shared_solution : Fixtures.sharedPairs.goal.holds Fixtures.sharedPairs.after.arena :=
  (native_outcome (x := Fixtures.sharedPairs) (by decide +kernel)).success rfl

/-- No proposed numbering can certify a self-referential view. -/
theorem cyclic_rejected (a : Arena) (weight : Nat → Nat) :
    checksOrder [.view 0] a weight = false := by
  simp [checksOrder, List.range_succ, targets, variableOf, Ty.children, Ty.layer,
    Types.Layer.children]

end Blood.Compiler.Infer.Tests
