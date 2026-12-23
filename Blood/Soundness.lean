import Blood.Checker

namespace Blood

/-- Every actual write lies at or below a declared path. -/
def Covers (declared actual : List Path) : Prop :=
  ∀ target ∈ actual, ∃ path ∈ declared, path <+: target

variable {n : Nat} {p : Program n} {s : Summary n}

private theorem validated (ok : validate p s = true) (f : Fin n) :
    Covers (s f) (writes s (p f)) := by
  simp only [validate, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at ok
  exact ok f (List.mem_finRange f)

private def pending (s : Summary n) : Work n → List Path
  | [] => []
  | (base, cmd) :: rest => (writes s cmd).map (base ++ ·) ++ pending s rest

private theorem coveredOfSubset {a b : List Path} (h : b ⊆ a) : Covers a b :=
  fun target mem => ⟨target, h mem, List.prefix_refl _⟩

/-- Expanding a call replaces a claim with its checked body. Both the claim
and the body's writes must be interpreted at the same absolute receiver. -/
private theorem step_covers (ok : validate p s = true) {todo next : Work n} {now : List Path}
    (step : Step p todo now next) :
    Covers (pending s todo) (now ++ pending s next) := by
  cases step with
  | write | seq =>
    apply coveredOfSubset
    simp [pending, writes]
  | left | right =>
    apply coveredOfSubset
    simp only [pending, writes, List.map_append, List.nil_append]
    intro path mem
    simp only [List.mem_append] at mem ⊢
    grind
  | @call base f receiver rest =>
    simp only [pending, writes, List.nil_append, List.map_map]
    intro path mem
    rcases List.mem_append.mp mem with inside | tail
    · obtain ⟨target, hit, rfl⟩ := List.mem_map.mp inside
      obtain ⟨claimed, listed, bound⟩ := validated ok f target hit
      refine ⟨base ++ (receiver ++ claimed), List.mem_append.mpr (.inl ?_), ?_⟩
      · exact List.mem_map.mpr ⟨claimed, listed, rfl⟩
      · simpa only [List.append_assoc, List.prefix_append_right_inj] using bound
    · exact ⟨path, List.mem_append.mpr (.inr tail), List.prefix_refl _⟩

private theorem trace_covers (ok : validate p s = true) {todo : Work n} {trace : List Path}
    (run : Trace p todo trace) : Covers (pending s todo) trace := by
  induction run with
  | stop => simp [Covers]
  | step step _ ih =>
    intro target mem
    rcases List.mem_append.mp mem with now | later
    · exact step_covers ok step target (List.mem_append.mpr (.inl now))
    · obtain ⟨path, pendingPath, below⟩ := ih target later
      obtain ⟨claim, listed, bound⟩ :=
        step_covers ok step path (List.mem_append.mpr (.inr pendingPath))
      exact ⟨claim, listed, bound.trans below⟩

variable {entry : Cmd n} {trace : List Path} {view : Path}

/-- This holds for any proposed summaries, including mutually recursive ones.
Induction is on execution steps, so no termination assumption on calls is needed. -/
theorem summary_sound (ok : validate p s = true) (run : Trace p [([], entry)] trace) :
    Covers (writes s entry) trace := by
  simpa [pending] using trace_covers ok run

/-- Disjointness from a covering path extends to each of its descendants. -/
theorem Covers.apart {claims : List Path} (bound : Covers claims trace)
    (ok : avoids view claims = true) :
    ∀ target ∈ trace, ¬ Overlap view target := by
  simp only [avoids, List.all_eq_true, decide_eq_true_eq] at ok
  intro target mem conflict
  obtain ⟨path, listed, bound⟩ := bound target mem
  apply ok path listed
  rcases conflict with ancestor | descendant
  · exact List.prefix_or_prefix_of_prefix ancestor bound
  · exact Or.inr (bound.trans descendant)

/-- No step replaces the protected path, any ancestor or any descendant. -/
theorem no_conflicting_write (ok : accepts p s entry view = true)
    (run : Trace p [([], entry)] trace) :
    ∀ target ∈ trace, ¬ Overlap view target := by
  simp only [accepts, Bool.and_eq_true] at ok
  exact (summary_sound ok.1 run).apart ok.2

end Blood
