import Blood.LLVM.SpecializeProof

namespace Blood.LLVM.Residual
open Blood.Scalar

variable {p : Plan} {s : Shadow} {n : Nat}

theorem sequence_correct (args : Args) {post : Shadow → Option Plan}
    {next : Frame → Option Answer}
    (cont : ∀ out plan, post out = some plan → next (out.realize args) = plan.eval args)
    {code : List Inst} (got : sequence post code s = some p) :
    (code.foldlM exec (s.realize args)).bind next = p.eval args := by
  induction code generalizing p s with
  | nil => exact cont s p got
  | cons i rest ih =>
    rw [sequence] at got
    obtain ⟨eff, step, got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨tail, compiled, eq⟩ := Option.bind_eq_some_iff.mp got
    cases eq
    rw [List.foldlM_cons, specialize_correct args step, Effect.realize, Plan.prepend_eval]
    by_cases h : eff.test.eval args = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
    · exact ih compiled
    · rfl

theorem handler_correct (args : Args) {kind : Runtime} {a : Answer} (ok : handler s kind = some a) :
    kind.invoke (s.realize args) = some a := by
  cases kind with
  | overflow | division | shift => exact ok
  | bounds idx size =>
    obtain ⟨i, left, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨n, right, eq⟩ := Option.bind_eq_some_iff.mp rest
    simp [Runtime.invoke, word_correct args left, word_correct args right]
    exact Option.some.inj eq

theorem walk_correct (args : Args) {bs : List Block} {pc : Label}
    (got : walk bs n pc s = some p) : run bs n pc (s.realize args) = p.eval args := by
  induction n generalizing pc s p with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at got
    obtain ⟨b, found, result⟩ := Option.bind_eq_some_iff.mp got
    simp only [run, found, Option.bind_eq_bind, Option.bind_some]
    refine sequence_correct args ?_ result
    intro out plan emitted
    generalize b.term = term at emitted ⊢
    cases term with
    | ret value =>
      obtain ⟨e, lookup, eq⟩ := Option.bind_eq_some_iff.mp emitted
      cases eq
      simp only [word_correct args lookup, Option.bind_some]
      rfl
    | trap kind site =>
      obtain ⟨answer, trapped, eq⟩ := Option.bind_eq_some_iff.mp emitted
      cases eq
      exact handler_correct args trapped
    | jump dest => exact ih emitted
    | branch cond yes no _ =>
      obtain ⟨test, read, both⟩ := Option.bind_eq_some_iff.mp emitted
      obtain ⟨l, left, rest⟩ := Option.bind_eq_some_iff.mp both
      obtain ⟨r, right, eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      simp only [flag_correct args read, Option.bind_some, Plan.eval]
      split <;> first | exact ih left | exact ih right

/-- Sound specialization for any function accepted by the checker. This
is equality, including the case of a failed guard that would be undefined
in the target. A completed translation must additionally rule that out. -/
theorem correct {f : Function} (ok : compile f n = some p) (a : Inputs f.abi) :
    f.eval n a = p.eval (inputs f.abi a) := by
  obtain ⟨b, found, got⟩ := Option.bind_eq_some_iff.mp ok
  simp only [Function.eval, found, Option.bind_eq_bind, Option.bind_some, initial_eq]
  exact walk_correct _ got

/-- An actual result is stable under any larger observation budget. -/
theorem certifies {f : Function} (ok : compile f n = some p) {a : Inputs f.abi} {answer : Answer}
    (h : p.eval (inputs f.abi a) = some answer) (extra : Nat) :
    f.eval (n + extra) a = some answer :=
  Function.eval_more ((correct ok a).trans h) extra

end Blood.LLVM.Residual
