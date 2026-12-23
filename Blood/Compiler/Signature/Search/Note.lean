import Blood.Compiler.Signature.Search.Lookup
import Blood.Compiler.Signature.Compact.Scan

namespace Blood.Compiler.Signature.Search
open Overlap (Key)

/-- sg_note_in scans a contiguous region containing all descendants,
but through mode may retain some of those paths. -/
def suffix (m : Mode) (p : ParamPath) (xs : List ParamPath) :=
  let region := xs.takeWhile fun q => decide (Covers p q)
  let tail := xs.dropWhile fun q => decide (Covers p q)
  region.filter (fun q => !decide (Subsumes m p q)) ++ tail

/-- The result of editing the sorted vector at the insertion point. -/
def splice (m : Mode) (ps : List ParamPath) (p : ParamPath) (pos : Nat) :=
  ps.take pos ++ p :: suffix m p (ps.drop pos)

/-- The two search calls either leave the row untouched or identify
the unique place and range in which an update can be needed. -/
def note (m : Mode) (ps : List ParamPath) (p : ParamPath) : Option (List ParamPath) := do
  if ps.isEmpty then return [p]
  let pos ← lower ps p
  if ← atPosition m ps p pos then return ps
  return splice m ps p pos

variable {ps : List ParamPath} {p a b : ParamPath} {pos : Nat} {m : Mode}

theorem Cut.before (c : Cut ps p pos) (mem : a ∈ ps.take pos) : Before a p := by
  obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_take] at read
  split at read
  next h => exact c.left read h
  next => contradiction

theorem Cut.after (c : Cut ps p pos) (mem : a ∈ ps.drop pos) : Le p a := by
  obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_drop] at read
  exact c.right read (Nat.le_add_right _ _)

/-- Once the scan encounters an unrelated key, no subsumed path
can occur later. This justifies retaining the entire unexamined tail. -/
theorem suffix_exact (m : Mode) (ord : ps.Pairwise Le) (le : ∀ q ∈ ps, Le p q) :
    suffix m p ps = ps.filter (fun q => !decide (Subsumes m p q)) := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head, rest⟩ := List.pairwise_cons.mp ord
    have smaller := le x List.mem_cons_self
    have after := fun q mem => le q (List.mem_cons_of_mem _ mem)
    by_cases covered : Covers p x
    · have next := ih rest after
      unfold suffix at next ⊢
      simp only [List.takeWhile_cons, List.dropWhile_cons, decide_eq_true covered, ite_true,
        List.filter_cons]
      split <;> simp [next]
    · have untouched : (x :: xs).filter (fun q => !decide (Subsumes m p q)) = x :: xs := by
        apply List.filter_eq_self.mpr
        intro q mem
        have sub : ¬ Subsumes m p q := by
          intro hit
          apply covered
          have ge : Le x q := by
            rcases List.mem_cons.mp mem with rfl | h
            · exact .refl _
            · exact head q h
          exact hit.toCovers.between smaller ge
        simp [sub]
      rw [untouched]
      simp [suffix, covered]

theorem Cut.splice_exact (c : Cut ps p pos) (ord : ps.Pairwise Le) (m : Mode) :
    splice m ps p pos =
      ps.take pos ++ p :: (ps.drop pos).filter (fun q => !decide (Subsumes m p q)) := by
  rw [splice, suffix_exact m ord.drop (fun _ h => c.after h)]

theorem Cut.canonical (c : Cut ps p pos) (can : Canonical m ps) (miss : ¬ Includes m ps p) :
    Canonical m (splice m ps p pos) := by
  rw [c.splice_exact can.sorted, Canonical, List.pairwise_append, List.pairwise_cons]
  have left := can.take (i := pos)
  have right := can.drop (i := pos)
  refine ⟨left, ⟨?_, right.filter _⟩, ?_⟩
  · intro q mem
    obtain ⟨later, kept⟩ := List.mem_filter.mp mem
    have notSub : ¬ Subsumes m p q := by simpa using kept
    refine ⟨?_, notSub⟩
    rcases (c.after later).or_eq with lt | rfl
    · exact lt
    · exact False.elim (notSub (.refl _ _))
  · intro x mem y member
    rcases List.mem_cons.mp member with rfl | h
    · exact ⟨c.before mem, fun hit => miss ⟨_, List.mem_of_mem_take mem, hit⟩⟩
    · have both : Canonical m (ps.take pos ++ ps.drop pos) := by
        rw [List.take_append_drop]
        exact can
      exact (List.pairwise_append.mp both).2.2 x mem y (List.mem_filter.mp h).1

theorem Cut.represents (c : Cut ps p pos) (ord : ps.Pairwise Le) (m : Mode) :
    Represents m (ps ++ [p]) (splice m ps p pos) := by
  rw [c.splice_exact ord]
  constructor
  · intro x mem
    rcases List.mem_append.mp mem with left | right
    · exact List.mem_append_left _ (List.mem_of_mem_take left)
    rcases List.mem_cons.mp right with rfl | kept
    · simp
    · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_filter.mp kept).1)
  · intro x mem
    by_cases sub : Subsumes m p x
    · exact ⟨_, List.mem_append_right _ List.mem_cons_self, sub⟩
    have old : x ∈ ps := by
      rcases List.mem_append.mp mem with h | fresh
      · exact h
      · obtain rfl := List.mem_singleton.mp fresh
        exact False.elim (sub (.refl _ _))
    rw [← List.take_append_drop pos ps] at old
    refine ⟨x, ?_, .refl _ _⟩
    rcases List.mem_append.mp old with before | after
    · exact List.mem_append_left _ before
    · exact List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_filter.mpr ⟨after, by simp [sub]⟩))

end Blood.Compiler.Signature.Search
