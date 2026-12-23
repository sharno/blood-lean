import Blood.Compiler.Overlap.Source.Visits

namespace Blood.Compiler.Overlap.Source
open Blood.Prove.Source (Environment Ref resolve)
open Blood.Prove.Source.Typed (Language Meaning Annotation Iteration iterate)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

theorem limit_correct (c : Chain) (xs ys : List c.Step) :
    (limit c).eval (meaning leaves) (xs, ys, ()) = some (min xs.length ys.length) := by
  have readLengths : (limit c).eval (meaning leaves) (xs, ys, ()) =
      if decide (xs.length < ys.length) then some xs.length else some ys.length := by
    cases c with
    | keys => rfl
    | raw s => cases s <;> rfl
  rw [readLengths]
  split <;> simp_all only [decide_eq_true_eq] <;> congr 1 <;> omega

theorem reference_correct (xs ys : List Key) :
    invoke reference leaves xs ys = some (compareSteps xs ys) := by
  have callback (n : Nat) :
      (fun i => referenceVisit.run (meaning leaves) (i, n, xs, ys, ())) = inspect id id xs ys :=
    funext (ref_visit xs ys n)
  have answer := survey_correct id (id : Verdict → Verdict) xs ys
  simp only [List.map_id, id_eq] at answer
  rw [← answer]
  unfold invoke reference
  rw [Prove.Source.Typed.Block.run]
  erw [limit_correct .keys xs ys]
  simp only [Option.bind_eq_bind, Option.bind_some]
  let n := min xs.length ys.length
  rw [Prove.Source.Typed.Block.run]
  dsimp [Prove.Source.Typed.Term.eval, literal, meaning, read, resolve, Ref.get,
    Option.get, Option.bind_eq_bind, Option.bind_some]
  erw [callback n]
  unfold survey
  simp only [Option.bind_eq_bind]
  congr 1
  funext action
  cases action with
  | leave => rfl
  | next =>
    change (if decide (xs.length = ys.length) then some Verdict.equal else some Verdict.proper) = _
    by_cases eq : xs.length = ys.length <;> simp [eq]

theorem scan_correct (s : Side) (xs ys : List (Chain.raw s).Step) :
    invoke (scan s) leaves xs ys =
      some (aliases (xs.map (project s)) (ys.map (project s))) := by
  have callback (n : Nat) :
      (fun i => (rawVisit s).run (meaning leaves) (i, n, xs, ys, ())) =
        inspect (project s) possible xs ys := funext (raw_visit s xs ys n)
  rw [← survey_raw]
  unfold invoke scan
  rw [Prove.Source.Typed.Block.run]
  erw [limit_correct (.raw s) xs ys]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Prove.Source.Typed.Block.run]
  have nRead :
      (read "n" (Γ := outer (.raw s)) (k := .size) (by simp [outer, resolve])).eval
        (meaning leaves) (min xs.length ys.length, xs, ys, ()) =
        some (min xs.length ys.length) := by cases s <;> rfl
  erw [nRead]
  dsimp [Prove.Source.Typed.Term.eval, literal, meaning, Option.bind_eq_bind, Option.bind_some]
  erw [callback (min xs.length ys.length)]
  unfold survey
  simp only [Option.bind_eq_bind]
  congr 1
  funext action
  cases action with
  | leave => rfl
  | next => by_cases h : xs.length = ys.length <;> simp [h, possible] <;> rfl

/-- The second layer of imports contains the verified scans. -/
def scans : Imports :=
  { leaves with
    compare := invoke reference leaves
    alias := fun s => invoke (scan s) leaves }

theorem reference_alias (xs ys : List Key) :
    invoke referenceAlias scans xs ys = some (aliases xs ys) := by
  let test := fun r => (Pattern.outcome .disjoint).select r
  change (((invoke reference leaves xs ys).bind fun r => some (test r).isSome).bind
    fun b => some (!b)) = _
  rw [reference_correct]
  unfold aliases
  cases compareSteps xs ys <;> rfl

/-- Root identity in a specific source vocabulary. -/
def sameRoot : (s : Side) → s.Root → s.Root → Bool
  | .cfg, a, b => decide (a = b)
  | .bir, a, b => decide (a = b)

theorem places_correct (s : Side) (a b : Location s) :
    invoke (places s) scans a b =
      some (sameRoot s a.root b.root &&
        aliases (a.steps.map (project s)) (b.steps.map (project s))) := by
  have form : invoke (places s) scans a b =
      if sameRoot s a.root b.root then invoke (scan s) leaves a.steps b.steps
      else some (sameRoot s a.root b.root) := by cases s <;> rfl
  rw [form, scan_correct]
  cases sameRoot s a.root b.root <;> rfl

end Blood.Compiler.Overlap.Source
