import Blood.Compiler.Overlap.Specification
import Blood.Compiler.Indices

namespace Blood.Compiler.Overlap

/-- The decision on exported places, including the root comparison. -/
def cfgAlias (p q : Place) : Bool :=
  decide (p.root = q.root) && aliases (p.steps.map Step.eraseIndex) (q.steps.map Step.eraseIndex)

variable {b : Body} {base i j : Nat} {p q : Place} {x y : Step Nat}

theorem false_separate (rejected : cfgAlias p q = false) : Separate p q := by
  by_cases roots : p.root = q.root
  · have noAlias : aliases (p.steps.map Step.eraseIndex) (q.steps.map Step.eraseIndex) = false :=
      by simpa [cfgAlias, roots] using rejected
    right
    constructor
    · intro h
      rw [prefix_alias h] at noAlias
      contradiction
    · intro h
      have yes := prefix_alias h
      unfold aliases at noAlias yes
      rw [compareSteps_symm, yes] at noAlias
      contradiction
  exact .inl roots

/-- The one-way implication above applies to every path, even a chain
outside the current type checker. This includes different visits to a
loop with different register values. -/
theorem evaluated (noAlias : cfgAlias p q = false) (same : p.root = q.root)
    (left right : Indices) :
    let a := p.steps.map (Step.evaluate left)
    let c := q.steps.map (Step.evaluate right)
    ¬ a <+: c ∧ ¬ c <+: a :=
  (false_separate noAlias).evaluated same left right

private theorem field_parent (typed : b.typed = true) {field : Nat}
    (found : b.project base (.field field) = some i) :
    ∃ slots more args, b.types[base]? = some (.named slots more args) := by
  have ok : ∀ proj ∈ b.projections, b.projectionOK proj = true := by
    simp only [Body.typed, Bool.and_eq_true, List.all_eq_true] at typed
    exact typed.1.1.2
  obtain ⟨proj, hit, _⟩ := Option.map_eq_some_iff.mp found
  have row := ok proj (List.mem_of_find?_eq_some hit)
  have pair := List.find?_some hit
  simp only [Bool.and_eq_true, beq_iff_eq] at pair
  obtain ⟨rfl, step⟩ := pair
  simp only [Body.projectionOK, Bool.and_eq_true, Option.any_eq_true, step] at row
  obtain ⟨ty, read, shape⟩ := row.1.1
  cases ty <;> first | contradiction | exact ⟨_, _, _, read⟩

private theorem index_parent {reg : Nat} (found : b.project base (.index reg) = some i) :
    b.types[base]? = some (.slice i) := by
  simp only [Body.project, Option.bind_eq_bind] at found
  obtain ⟨ty, read, rest⟩ := Option.bind_eq_some_iff.mp found
  cases ty <;> try contradiction
  obtain ⟨_, _, choice⟩ := Option.bind_eq_some_iff.mp rest
  split at choice
  · cases choice
    exact read
  · contradiction

/-- Common parent types rule out a field versus element mismatch.
Matching index projections can use unrelated registers. -/
theorem project_pair (typed : b.typed = true) (left : b.project base x = some i)
    (right : b.project base y = some j) :
    (x.eraseIndex = y.eraseIndex ∧ i = j) ∨ Split x.eraseIndex y.eraseIndex := by
  cases x <;> cases y <;> try contradiction
  · rename_i f g
    by_cases same : f = g
    · subst g
      exact .inl ⟨rfl, Option.some.inj (left.symm.trans right)⟩
    exact .inr (.field same)
  · obtain ⟨_, _, _, h⟩ := field_parent typed left
    rw [index_parent right] at h
    cases h
  · obtain ⟨_, _, _, h⟩ := field_parent typed right
    rw [index_parent left] at h
    cases h
  · exact .inl ⟨rfl, Ty.slice.inj (Option.some.inj ((index_parent left).symm.trans
      (index_parent right)))⟩

theorem projected_alias (typed : b.typed = true) {as bs : List (Step Nat)}
    (left : as.foldlM b.project base = some i) (right : bs.foldlM b.project base = some j) :
    let a := as.map Step.eraseIndex
    let c := bs.map Step.eraseIndex
    aliases a c = true ↔ a <+: c ∨ c <+: a := by
  constructor
  · induction as generalizing bs base with
    | nil => simp
    | cons x xs ih =>
      cases bs with
      | nil => simp
      | cons y ys =>
        rw [List.foldlM_cons] at left right
        obtain ⟨a, read, run⟩ := Option.bind_eq_some_iff.mp left
        obtain ⟨c, other, rest⟩ := Option.bind_eq_some_iff.mp right
        rcases project_pair typed read other with ⟨same, rfl⟩ | apart
        · simpa [aliases, compareSteps, same] using ih run rest
        · simp [aliases, compareSteps, apart.ne, disjoint_iff.mpr apart]
  · rintro (l | r)
    · exact prefix_alias l
    · unfold aliases
      rw [compareSteps_symm]
      exact prefix_alias r

/-- Equivalence with the verifier's slot-separation check. On arbitrary
untyped paths, non-prefix alone would be insufficient. -/
theorem cfgAlias_iff (typed : b.typed = true) {t u : Ty}
    (left : b.typeOf p = some t) (right : b.typeOf q = some u) :
    cfgAlias p q = false ↔ Separate p q := by
  refine ⟨false_separate, ?_⟩
  rintro (different | apart)
  · simp [cfgAlias, different]
  by_cases same : p.root = q.root
  · obtain ⟨_, lt, _⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨_, rt, _⟩ := Option.bind_eq_some_iff.mp right
    unfold Body.typeId at lt rt
    rw [same] at lt
    obtain ⟨base, root, xs⟩ := Option.bind_eq_some_iff.mp lt
    rw [root, Option.bind_some] at rt
    simp only [cfgAlias, same, decide_true, Bool.true_and]
    apply Bool.eq_false_iff.mpr
    intro yes
    exact ((projected_alias typed xs rt).mp yes).elim apart.1 apart.2
  simp [cfgAlias, same]

/-- Obtain the pair check without depending on which slot appeared
first in the compiler output. -/
theorem slots (v : Verified b) (left : p ∈ b.parameters) (right : q ∈ b.parameters)
    (distinct : p ≠ q) : b.Compatible p q := by
  have pairs := of_decide_eq_true (Bool.and_eq_true_iff.mp v.layout).1
  let R := fun a c => a = c ∨ b.Compatible a c
  have forward : b.parameters.Pairwise R := pairs.imp fun h => Or.inr h
  have backward : b.parameters.Pairwise (flip R) := by
    apply pairs.imp
    rintro a c ⟨diff, (sep | shared)⟩
    · exact .inr ⟨Ne.symm diff, .inl (sep.imp Ne.symm And.symm)⟩
    · exact .inr ⟨Ne.symm diff, .inr shared.symm⟩
  have all := List.Pairwise.forall_of_forall_of_flip (R := R) (fun _ _ => Or.inl rfl) forward backward
  exact (all left right).resolve_left distinct

theorem slot_type (v : Verified b) (mem : p ∈ b.parameters) : ∃ t, b.typeOf p = some t := by
  have known := List.all_eq_true.mp (Bool.and_eq_true_iff.mp v.layout).2 _ mem
  simp only [Option.any_eq_true] at known
  obtain ⟨t, ok, _⟩ := known
  exact ⟨t, ok⟩

/-- If the compiler's shared decision classifies distinct checked slots
as possible aliases, the verifier enforces read-only treatment of the
entire containing parameter. This is stronger than waiting for the two
registers to evaluate to equal indices. -/
theorem alias_read_only (v : Verified b) (left : p ∈ b.parameters) (right : q ∈ b.parameters)
    (distinct : p ≠ q) (possible : cfgAlias p q = true) :
    p.root = q.root ∧ ∀ t ∈ b.touches, t.place.root = p.root → t.mode = .read := by
  have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp possible).1
  refine ⟨eq, ?_⟩
  rcases (slots v left right distinct).2 with apart | shared
  · obtain ⟨_, a⟩ := slot_type v left
    obtain ⟨_, c⟩ := slot_type v right
    rw [(cfgAlias_iff v.typed a c).mpr apart] at possible
    contradiction
  exact (shared_index_safe (typed_effects v.typed) shared.1).2

end Blood.Compiler.Overlap
