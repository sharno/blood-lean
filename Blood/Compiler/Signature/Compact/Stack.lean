import Blood.Compiler.Signature.Canonical

namespace Blood.Compiler.Signature.Compact
open Overlap (Key)

/-- Logical content of the already written part of the vector, its
ancestor stack, and the buffer receiving dropped strict descendants. -/
structure State where
  /-- Prefix of length w. -/
  kept : List ParamPath
  /-- Paths at the stack's indices, top first. -/
  stack : List ParamPath
  /-- Paths transferred to the held partition in the storage variant. -/
  moved : List ParamPath

/-- A chain of prefixes, with longer prefixes near the top. -/
def Chain (xs : List ParamPath) := xs.Pairwise fun x y => Covers y x

/-- Pop until an ancestor of the current path is reached. -/
def prune (p : ParamPath) (xs : List ParamPath) :=
  xs.dropWhile fun x => !decide (Covers x p)

/-- Only the top surviving ancestor is tested. -/
def representative (m : Mode) (p : ParamPath) (xs : List ParamPath) : Option ParamPath :=
  xs.head?.filter fun q => decide (Subsumes m q p)

/-- Keep a fresh path or drop it, distinguishing strict descendants
from exact duplicates. -/
def State.place (s : State) (m : Mode) (p : ParamPath) (active : List ParamPath) : State :=
  match representative m p active with
  | none => ⟨s.kept ++ [p], p :: active, s.moved⟩
  | some q => ⟨s.kept, active, if p = q then s.moved else s.moved ++ [p]⟩

/-- One sorted input. -/
def State.step (s : State) (m : Mode) (p : ParamPath) : State :=
  s.place m p (prune p s.stack)

/-- The boundary conditions between processed and pending paths. -/
structure Valid (s : State) (m : Mode) (past future : List ParamPath) : Prop where
  /-- All retained paths are minimal and sorted. -/
  canonical : Canonical m s.kept
  /-- Every seen path is represented. -/
  represents : Represents m past s.kept
  /-- Precisely the discarded strict descendants are promoted. -/
  promoted : ∀ x, x ∈ s.moved ↔ x ∈ past ∧ x ∉ s.kept
  /-- Active prefixes are nested. -/
  chain : Chain s.stack
  /-- Every stack entry is an actual retained path. -/
  active : ∀ x ∈ s.stack, x ∈ s.kept
  /-- All still-useful ancestors are on the stack. -/
  complete : ∀ p ∈ future, ∀ q ∈ s.kept, Covers q p → q ∈ s.stack
  /-- Scanning in sorted order. -/
  advance : ∀ q ∈ s.kept, ∀ p ∈ future, Le q p

variable {s : State} {m : Mode} {a b p q : ParamPath} {xs past rest : List ParamPath}

theorem Chain.pruned (chain : Chain xs) (p : ParamPath) : Chain (prune p xs) :=
  List.Pairwise.sublist (List.dropWhile_sublist _) chain

theorem Chain.mem (chain : Chain xs) : q ∈ prune p xs ↔ q ∈ xs ∧ Covers q p := by
  induction xs with
  | nil => simp [prune]
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp chain
    by_cases hit : Covers x p
    · rw [prune, List.dropWhile_cons_of_neg (by simp [hit])]
      refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
      rcases List.mem_cons.mp h with rfl | mem
      · exact hit
      · exact (head q mem).trans hit
    · rw [prune, List.dropWhile_cons_of_pos (by simp [hit])]
      change q ∈ prune p xs ↔ _
      rw [ih tail, List.mem_cons]
      grind

/-- The top is sufficient because a subsuming ancestor's cutoff is
already met by every longer prefix of the current path. -/
theorem Valid.found (ok : Valid s m past (p :: rest))
    (found : representative m p (prune p s.stack) = some q) :
    q ∈ s.kept ∧ Subsumes m q p := by
  unfold representative at found
  obtain ⟨head, hit⟩ := Option.filter_eq_some_iff.mp found
  have mem := List.mem_of_mem_head? head
  exact ⟨ok.active q (ok.chain.mem.mp mem).1, of_decide_eq_true hit⟩

theorem Valid.absent (ok : Valid s m past (p :: rest))
    (miss : representative m p (prune p s.stack) = none) : ¬ Includes m s.kept p := by
  rintro ⟨a, mem, subsumes⟩
  have live := ok.complete p (by simp) _ mem subsumes.toCovers
  have active : a ∈ prune p s.stack := ok.chain.mem.mpr ⟨live, subsumes.toCovers⟩
  have chain := ok.chain.pruned p
  cases eq : prune p s.stack with
  | nil => rw [eq] at active; contradiction
  | cons q qs =>
    have cover := (ok.chain.mem (q := q) (p := p) |>.mp (by rw [eq]; simp)).2
    rw [eq] at chain active miss
    have pre : Covers a q := by
      rcases List.mem_cons.mp active with rfl | member
      · exact .refl _
      · exact (List.pairwise_cons.mp chain).1 a member
    have hit := (subsumes.between pre.le cover).2
    simp [representative, hit] at miss

/-- Every retained ancestor needed in a subsequent iteration
survives this iteration's pruning. -/
theorem Valid.future (ok : Valid s m past (p :: rest)) (ord : (p :: rest).Pairwise Le)
    (later : b ∈ rest) (mem : q ∈ s.kept) (covers : Covers q b) :
    q ∈ prune p s.stack :=
  ok.chain.mem.mpr ⟨ok.complete b (List.mem_cons_of_mem _ later) q mem covers,
    covers.between (ok.advance q mem p List.mem_cons_self)
      ((List.pairwise_cons.mp ord).1 b later)⟩

end Blood.Compiler.Signature.Compact
