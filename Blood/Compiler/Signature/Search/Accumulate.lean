import Blood.Compiler.Signature.Search.Note
import Blood.Compiler.Signature.Merge

namespace Blood.Compiler.Signature.Search
open Overlap (Key)

variable {ps xs ys : List ParamPath} {p : ParamPath} {m : Mode}

private theorem same (can : Canonical m ys) (rep : Represents m xs ys) :
    ys = (Compact.normalize m xs).kept := by
  have computed := Compact.normalize_ok m xs
  exact can.unique computed.canonical fun p =>
    (rep.iff_includes p).trans (computed.represents.iff_includes p).symm

/-- An incremental insertion computes exactly the unique normal form
of all previous entries and the new path. -/
theorem note_exact (can : Canonical m ps) (width : ps.length < 2^64) (p : ParamPath) :
    note m ps p = some (Compact.normalize m (ps ++ [p])).kept := by
  cases ps with
  | nil => rfl
  | cons x xs =>
    obtain ⟨pos, run, cut⟩ := lower_exact can.sorted width p
    simp only [note, List.isEmpty_cons, Bool.false_eq_true, ite_false, run,
      Option.bind_eq_bind, Option.bind_some, atPosition_exact can width cut]
    by_cases hit : Includes m (x :: xs) p
    · rw [ite_eq_left (decide_eq_true hit)]
      apply congrArg some
      apply same can
      refine ⟨fun a mem => List.mem_append_left _ mem, ?_⟩
      intro q member
      rcases List.mem_append.mp member with old | added
      · exact ⟨_, old, .refl _ _⟩
      · rw [List.mem_singleton.mp added]
        exact hit
    · rw [ite_eq_right (by simp [hit])]
      exact congrArg some (same (cut.canonical can hit) (cut.represents can.sorted _))

theorem canonical_snoc (rep : Represents m xs ps) (p : ParamPath) :
    (Compact.normalize m (ps ++ [p])).kept = (Compact.normalize m (xs ++ [p])).kept := by
  have left := Compact.normalize_ok m (ps ++ [p])
  have right := Compact.normalize_ok m (xs ++ [p])
  apply left.canonical.unique right.canonical
  intro q
  rw [left.represents.iff_includes, right.represents.iff_includes, includes_append,
    includes_append, rep.iff_includes]

/-- Repeated insertions in the input order. -/
def accumulate (m : Mode) (ps xs : List ParamPath) :=
  xs.foldlM (note m) ps

theorem note_cost {next : List ParamPath} (hit : note m ps p = some next) :
    next.length ≤ ps.length + 1 := by
  unfold note at hit
  split at hit
  next =>
    cases hit
    simp
  next =>
    obtain ⟨pos, _, run⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨sub, _, part⟩ := Option.bind_eq_some_iff.mp run
    split at part
    next => cases part; omega
    next =>
      cases part
      unfold splice suffix
      dsimp only
      have whole := List.takeWhile_append_dropWhile (l := ps.drop pos)
        (p := fun q => decide (Covers p q))
      have h := congrArg List.length whole
      rw [List.length_append, List.length_drop] at h
      simp only [List.length_append, List.length_take, List.length_cons]
      have := List.length_filter_le (fun q => !decide (Subsumes m p q))
        ((ps.drop pos).takeWhile fun q => decide (Covers p q))
      omega

/-- Batch compaction and incremental insertion agree for any ordering
of the inputs, counting duplicates against the capacity bound. -/
theorem accumulate_exact (rep : Represents m ys ps) (can : Canonical m ps)
    (width : ps.length + xs.length < 2^64) :
    accumulate m ps xs = some (Compact.normalize m (ys ++ xs)).kept := by
  induction xs generalizing ys ps with
  | nil =>
    rw [List.append_nil, ← same can rep]
    rfl
  | cons p xs ih =>
    rw [List.length_cons] at width
    have run := note_exact can (by omega) p
    rw [canonical_snoc rep] at run
    have upper := note_cost run
    have ok := Compact.normalize_ok m (ys ++ [p])
    have done := ih ok.represents ok.canonical (by omega)
    rw [List.append_assoc, List.singleton_append] at done
    rw [accumulate, List.foldlM_cons, run]
    exact done

theorem from_empty (m : Mode) (width : xs.length < 2^64) :
    accumulate m [] xs = some (Compact.normalize m xs).kept :=
  accumulate_exact (ys := []) ⟨fun _ h => h, fun _ h => by contradiction⟩
    List.Pairwise.nil (by simpa)

/-- Duplicates and discovery order can differ from the input used to
construct the reference row. -/
theorem reorder (m : Mode) (width : xs.length < 2^64) (members : ∀ p, p ∈ xs ↔ p ∈ ys) :
    accumulate m [] xs = some (Compact.normalize m ys).kept := by
  rw [from_empty m width]
  have a := Compact.normalize_ok m xs
  have b := Compact.normalize_ok m ys
  apply congrArg some
  apply a.canonical.unique b.canonical
  intro p
  rw [a.represents.iff_includes, b.represents.iff_includes]
  simp only [Includes, members]

end Blood.Compiler.Signature.Search
