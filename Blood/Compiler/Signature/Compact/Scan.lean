import Blood.Compiler.Signature.Compact.Stack

namespace Blood.Compiler.Signature.Compact
open Overlap (Key)

variable {s : State} {m : Mode} {p q : ParamPath} {past rest : List ParamPath}

/-- An uncovered entry cannot be a duplicate of any earlier input,
including entries discarded on previous iterations. -/
theorem Valid.take (ok : Valid s m past (p :: rest)) (ord : (p :: rest).Pairwise Le)
    (new : ¬ Includes m s.kept p) :
    Valid ⟨s.kept ++ [p], p :: prune p s.stack, s.moved⟩ m (past ++ [p]) rest := by
  have unseen : p ∉ past := fun h => new (ok.represents.covers p h)
  have distinct : ∀ a ∈ s.kept, Before a p := by
    intro a mem
    rcases (ok.advance a mem p List.mem_cons_self).or_eq with lt | rfl
    · exact lt
    · exact False.elim (unseen (ok.represents.origin a mem))
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨ok.canonical, List.pairwise_singleton _ _, ?_⟩
    intro a mem x h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨distinct a mem, fun hit => new ⟨a, mem, hit⟩⟩
  · constructor
    · intro x mem
      exact List.mem_append.mpr ((List.mem_append.mp mem).imp_left (ok.represents.origin x))
    · intro x mem
      rcases List.mem_append.mp mem with old | fresh
      · obtain ⟨y, seen, sub⟩ := ok.represents.covers x old
        exact ⟨y, List.mem_append_left _ seen, sub⟩
      · obtain rfl := List.mem_singleton.mp fresh
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), .refl _ _⟩
  · intro x
    simp only [ok.promoted, List.mem_append, List.mem_singleton]
    grind
  · exact List.pairwise_cons.mpr ⟨fun _ h => (ok.chain.mem.mp h).2, ok.chain.pruned p⟩
  · intro a mem
    rcases List.mem_cons.mp mem with rfl | live
    · simp
    · exact List.mem_append_left _ (ok.active a (ok.chain.mem.mp live).1)
  · intro b later a mem cover
    rcases List.mem_append.mp mem with prior | h
    · exact List.mem_cons_of_mem _ (ok.future ord later prior cover)
    · simp [List.mem_singleton.mp h]
  · intro a mem b later
    rcases List.mem_append.mp mem with prior | h
    · exact ok.advance a prior b (List.mem_cons_of_mem _ later)
    · rw [List.mem_singleton.mp h]
      exact (List.pairwise_cons.mp ord).1 b later

/-- Dropping a strict extension records it. Dropping a duplicate does
not generate an extra held entry. -/
theorem Valid.skip (ok : Valid s m past (p :: rest)) (ord : (p :: rest).Pairwise Le)
    (prior : q ∈ s.kept) (hit : Subsumes m q p) :
    Valid ⟨s.kept, prune p s.stack, if p = q then s.moved else s.moved ++ [p]⟩
      m (past ++ [p]) rest := by
  refine ⟨ok.canonical, ?_, ?_, ok.chain.pruned p, ?_, ?_, ?_⟩
  · constructor
    · exact fun x mem => List.mem_append_left _ (ok.represents.origin _ mem)
    · intro x mem
      rcases List.mem_append.mp mem with seen | fresh
      · exact ok.represents.covers x seen
      · rw [List.mem_singleton.mp fresh]
        exact ⟨q, prior, hit⟩
  · intro x
    by_cases same : p = q
    · subst q
      simp only [ite_true, ok.promoted, List.mem_append, List.mem_singleton]
      grind
    · have absent : p ∉ s.kept := fun h => same (ok.canonical.separate prior h hit).symm
      simp only [ite_eq_right same, ok.promoted, List.mem_append, List.mem_singleton]
      grind
  · exact fun x h => ok.active _ (ok.chain.mem.mp h).1
  · exact fun _ h _ mem => ok.future ord h mem
  · exact fun _ mem _ h => ok.advance _ mem _ (List.mem_cons_of_mem _ h)

theorem Valid.step (ok : Valid s m past (p :: rest)) (ord : (p :: rest).Pairwise Le) :
    Valid (s.step m p) m (past ++ [p]) rest := by
  rw [State.step, State.place]
  cases result : representative m p (prune p s.stack) with
  | none => exact ok.take ord (ok.absent result)
  | some q =>
    obtain ⟨mem, hit⟩ := ok.found result
    exact ok.skip ord mem hit

/-- Empty output state with no active or promoted entries. -/
def initial : State := ⟨[], [], []⟩

theorem start (m : Mode) (rest : List ParamPath) : Valid initial m [] rest := by
  constructor
  · exact List.Pairwise.nil
  · exact ⟨fun _ h => h, fun _ h => by contradiction⟩
  · simp [initial]
  · exact List.Pairwise.nil
  · exact fun _ h => h
  · simp [initial]
  · simp [initial]

/-- A single linear pass over already sorted input. -/
def scan (m : Mode) (xs : List ParamPath) (s : State := initial) : State :=
  xs.foldl (fun st p => st.step m p) s

theorem Valid.scan (ok : Valid s m past rest) (ord : rest.Pairwise Le) :
    Valid (Compact.scan m rest s) m (past ++ rest) [] := by
  induction rest generalizing past s with
  | nil => simpa [Compact.scan] using ok
  | cons p rest ih =>
    have next := ih (ok.step ord) (List.pairwise_cons.mp ord).2
    simpa [Compact.scan] using next

/-- Canonicalization contract, including exact storage promotion. -/
structure Result (m : Mode) (src : List ParamPath) (out : State) : Prop where
  /-- Sorted incomparable entries. -/
  canonical : Canonical m out.kept
  /-- The original path set has the same meaning. -/
  represents : Represents m src out.kept
  /-- All and only the dropped strict descendants. -/
  promoted : ∀ x, x ∈ out.moved ↔ x ∈ src ∧ x ∉ out.kept

theorem correct {src : List ParamPath} (ordered : Sorted src rest) (m : Mode) :
    Result m src (scan m rest) := by
  have ok := (start m rest).scan ordered.order
  rw [List.nil_append] at ok
  exact ⟨ok.canonical, ⟨fun x h => ordered.perm.mem_iff.mp (ok.represents.origin _ h),
    fun x h => ok.represents.covers _ (ordered.perm.mem_iff.mpr h)⟩,
    fun x => (ok.promoted x).trans (and_congr_left' ordered.perm.mem_iff)⟩

/-- Executable reference model, with ties in any order admissible. -/
def normalize (m : Mode) (ps : List ParamPath) := scan m (sort ps)

theorem normalize_ok (m : Mode) (ps : List ParamPath) :
    Result m ps (normalize m ps) := correct (sorted ps) m

end Blood.Compiler.Signature.Compact
