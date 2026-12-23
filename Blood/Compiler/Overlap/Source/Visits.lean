import Blood.Compiler.Overlap.Source.Survey

namespace Blood.Compiler.Overlap.Source
open Blood.Prove.Source (Environment Ref resolve)
open Blood.Prove.Source.Typed (Language Meaning Annotation Iteration iterate)

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

theorem ref_visit (xs ys : List Key) (n i : Nat) :
    referenceVisit.run (meaning leaves) (i, n, xs, ys, ()) = inspect id id xs ys i := by
  change (((xs[i]?).bind fun a => (ys[i]?).bind fun b => invoke equality empty a b).bind
    fun eq => if eq then some Iteration.next else
      (((xs[i]?).bind fun a => (ys[i]?).bind fun b => invoke splitStep empty a b).bind
        fun separate => if separate then some (.leave Verdict.disjoint) else some (.leave Verdict.unknown))) = _
  cases left : xs[i]? with
  | none => simp [inspect, left]
  | some x =>
    cases right : ys[i]? with
    | none => simp [inspect, left, right]
    | some y =>
      by_cases h : x = y <;> cases d : disjoint x y <;>
        simp [inspect, left, right, equality_correct, split_correct, h, d]

/-- A single iteration as executed in the CFG and BIR scans. -/
def raw (s : Side) (xs ys : List (Chain.raw s).Step) (i : Nat) :
    Option (Iteration Bool) := do
  let a ← (xs[i]?).bind (leaves.project s)
  let b ← (ys[i]?).bind (leaves.project s)
  if ← invoke equality empty a b then return .next
  let neg ← (invoke splitStep empty a b).bind (fun d => some (!d))
  return .leave neg

theorem raw_visit (s : Side) (xs ys : List (Chain.raw s).Step) (n i : Nat) :
    (rawVisit s).run (meaning leaves) (i, n, xs, ys, ()) =
      inspect (project s) possible xs ys i := by
  have run : (rawVisit s).run (meaning leaves) (i, n, xs, ys, ()) = raw s xs ys i := by
    cases s <;> rfl
  rw [run]
  have project_eq (x) : leaves.project s x = some (project s x) :=
    project_correct empty s x
  cases left : xs[i]? with
  | none => simp [raw, inspect, left]
  | some x =>
    cases right : ys[i]? with
    | none => simp [raw, inspect, project_eq, left, right]
    | some y =>
      by_cases h : project s x = project s y <;> cases d : disjoint (project s x) (project s y) <;>
        simp [raw, inspect, project_eq, left, right, equality_correct, split_correct, h, d, possible]

end Blood.Compiler.Overlap.Source
