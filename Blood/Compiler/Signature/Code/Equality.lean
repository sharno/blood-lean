import Blood.Compiler.Signature.Code.Visit

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

attribute [local simp] Prove.Source.Typed.Context.leave

variable {eq : Equality} (lib : Calls) {xs ys : List Key}

theorem loop_steps (correct : Exact eq) (len : xs.length ≤ ys.length) :
    iterate (fun i => checkSteps.run (meaning eq lib) (i, xs, ys, ())) 0 xs.length =
      some (if xs <+: ys then .next else .leave false) :=
  check_range len (fun _ h => check_steps lib correct h (Nat.lt_of_lt_of_le h len))

theorem run_eq (correct : Exact eq) (xs ys : List Key) :
    stepsEq.body.run (meaning eq lib) (xs, ys, ()) = some (decide (xs = ys)) := by
  simp [stepsEq, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval, read,
    resolve, Ref.get, meaning, unary, binary, literal]
  by_cases same : xs.length = ys.length
  · erw [ite_eq_left same, loop_steps lib correct (Nat.le_of_eq same)]
    by_cases pre : xs <+: ys
    · have h := pre.eq_of_length_le (Nat.le_of_eq same.symm)
      simp [h]
    · have diff : xs ≠ ys := by rintro rfl; exact pre (List.prefix_refl _)
      simp [pre, diff]
  · have diff : xs ≠ ys := fun eq => same (congrArg List.length eq)
    simp [same, diff]

theorem run_starts (correct : Exact eq) (xs ys : List Key) :
    starts.body.run (meaning eq lib) (xs, ys, ()) = some (decide (xs <+: ys)) := by
  simp [starts, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval, read,
    resolve, Ref.get, meaning, unary, binary, literal]
  by_cases len : xs.length ≤ ys.length
  · erw [ite_eq_right (Nat.not_lt_of_le len), loop_steps lib correct len]
    split <;> simp_all
  · have miss : ¬ xs <+: ys := fun h => len h.length_le
    simp [Nat.lt_of_not_ge len, miss]

theorem loop_paths (correct : Exact eq) {a b : ParamPath} (len : a.steps.length ≤ b.steps.length) :
    iterate (fun i => checkPaths.run (meaning eq lib) (i, a, b, ())) 0 a.steps.length =
      some (if a.steps <+: b.steps then .next else .leave false) :=
  check_range len (fun _ h => check_paths lib correct h (Nat.lt_of_lt_of_le h len))

theorem run_covers (correct : Exact eq) (a b : ParamPath) :
    covers.body.run (meaning eq lib) (a, b, ()) = some (decide (Covers a b)) := by
  simp [covers, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval, read,
    resolve, Ref.get, meaning, unary, binary, literal]
  by_cases same : a.input = b.input
  · by_cases len : a.steps.length ≤ b.steps.length
    · simp [same, Nat.not_lt_of_le len]
      erw [loop_paths lib correct len]
      by_cases hit : a.steps <+: b.steps
      · simp [hit, show Covers a b from ⟨same, hit⟩]
      · simp [hit, show ¬ Covers a b from fun h => hit h.prefixOf]
    · have miss : ¬ Covers a b := fun h => len h.prefixOf.length_le
      simp [same, Nat.lt_of_not_ge len, miss]
  · have miss : ¬ Covers a b := fun h => same h.same
    simp [same, miss]

end Blood.Compiler.Signature.Code
