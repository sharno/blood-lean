import Blood.Compiler.Resources

/-! Distinct register names are not evidence of distinct elements. Replace
a register with its evaluated index, then relate the resulting place to the
graph's single, index-independent effect and origin class. -/
namespace Blood.Compiler

/-- An actual element number, distinct from the ordinal of an index temporary. -/
structure Index where
  /-- Zero-based position. -/
  position : Nat
deriving DecidableEq

/-- Compute the runtime projection represented by one place step. -/
def Step.evaluate (values : Indices) : Step Nat → Step Index
  | .field i => .field i
  | .index t => .index ⟨values t⟩
  | .deref => .deref
  | .unionField i => .unionField i
  | .payload v i => .payload v i

@[simp] theorem erase_evaluation (values : Indices) (steps : List (Step Nat)) :
    (steps.map (Step.evaluate values)).map Step.eraseIndex = steps.map Step.eraseIndex := by
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  cases s <;> rfl

/-- Equal dynamic indices cannot cause separately allocated slots to
alias. Even register valuations from two different visits are allowed. -/
theorem Separate.evaluated {p q : Place} (apart : Separate p q) (same : p.root = q.root)
    (left right : Indices) :
    let a := p.steps.map (Step.evaluate left)
    let b := q.steps.map (Step.evaluate right)
    ¬ a <+: b ∧ ¬ b <+: a := by
  obtain ⟨ab, ba⟩ := apart.resolve_left (fun ne => ne same)
  constructor
  · intro sub
    exact ab (by simpa only [erase_evaluation] using sub.map Step.eraseIndex)
  · intro sub
    exact ba (by simpa only [erase_evaluation] using sub.map Step.eraseIndex)

/-- Every actual index represented by a held-source claim is a member of
the same declared family. A held borrow never widens to storage. -/
theorem held_indices {input : Nat} {pattern : List (Step Unit)} {place : Place}
    (claim : (Source.held input pattern).covers (.held place)) (values : Indices) :
    place.root = .local input ∧
      pattern = (place.steps.map (Step.evaluate values)).map Step.eraseIndex := by
  simpa only [Source.covers, erase_evaluation] using claim

variable {b : Body} {i : Nat} {block : Block}

/-- Copying preserves the distinction between scalar data and handles. -/
theorem Ty.copyable_cases {ty : Ty} (copy : ty.copyable = true) :
    ty.bits = true ∨ ∃ elem, ty = .view elem := by
  rcases Bool.or_eq_true_iff.mp copy with bits | view
  · exact .inl bits
  · right
    cases ty <;> first | contradiction | exact ⟨_, rfl⟩

/-- An indexed input may be represented twice when two indices coincide.
The two representatives can only duplicate bits or a shared handle. -/
theorem shared_index_value {p : Place} {α : Type} (labels : Place → α)
    (shared : b.sharedIndex p = true) :
    b.initialCell labels p = .bits ∨ b.initialCell labels p = .loan (.held p) := by
  unfold Body.sharedIndex at shared
  split at shared <;> try contradiction
  simp only [Bool.and_eq_true, Option.any_eq_true] at shared
  obtain ⟨ty, found, copy⟩ := shared.2
  rw [Body.initialCell, found]
  rcases Ty.copyable_cases copy with bits | ⟨_, rfl⟩
  · cases ty <;> first | contradiction | exact .inl rfl
  · exact .inr rfl

theorem typed_effects (typed : b.typed = true) : b.checkEffects = true := by
  simp only [Body.typed, Bool.and_eq_true] at typed
  exact typed.1.1.1.1.2

/-- Every access to the entire parent allocation is read-only, even
through another register. Only the effect check is needed for this. -/
theorem shared_index_safe {p : Place} (valid : b.checkEffects = true)
    (shared : b.sharedIndex p = true) :
    (∃ ty, b.typeOf p = some ty ∧ ty.copyable = true) ∧
    ∀ t ∈ b.touches, t.place.root = p.root → t.mode = .read := by
  unfold Body.sharedIndex at shared
  split at shared <;> try contradiction
  rename_i j _ root _
  simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at shared
  refine ⟨shared.2, ?_⟩
  intro t member same
  have allowed := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 t member
  have inside : j < b.binders.length := (List.getElem?_eq_some_iff.mp shared.1).choose
  cases action : t.mode with
  | read => rfl
  | change =>
    simp only [Body.checkTouch, same, root, Touch.external, decide_eq_true inside,
      shared.1, action] at allowed
    simp at allowed

/-- When two compatible slots have overlapping runtime addresses, neither
can be changed by the verified body. -/
theorem overlapping_reads {p q : Place} (typed : b.typed = true)
    (slots : b.Compatible p q) (same : p.root = q.root) (left right : Indices)
    (overlap : p.steps.map (Step.evaluate left) <+: q.steps.map (Step.evaluate right) ∨
      q.steps.map (Step.evaluate right) <+: p.steps.map (Step.evaluate left)) :
    ∀ t ∈ b.touches, t.place.root = p.root → t.mode = .read := by
  rcases slots.2 with separate | shared
  · have disjoint := separate.evaluated same left right
    exact False.elim (overlap.elim disjoint.1 disjoint.2)
  · exact (shared_index_safe (typed_effects typed) shared.1).2

/-- Indexing cannot move ownership out of the selected element in the
supported slice fragment. The result is a bit copy or a forwarded handle. -/
theorem indexed_read (typed : b.typed = true) (found : b.blocks[i]? = some block)
    {dst : Nat} {site : Site} (read : Op.read dst site ∈ block.ops)
    (indexed : site.place.indexed = true) :
    site.release = .copy ∧ ∃ ty, b.typeOf site.place = some ty ∧ b.typeOf (temp dst) = some ty ∧
      (ty.bits = true ∨ ∃ elem, ty = .view elem) := by
  have ok := (typed_block typed found).1 _ read
  simp only [Body.opOK, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨ty, src, mode, dest⟩ := ok
  cases h : site.release <;> cases u : site.how <;>
    simp [Site.permits, indexed, h, u] at mode
  all_goals exact ⟨rfl, ty, src, dest, Ty.copyable_cases mode⟩

/-- A supported element write can only replace a scalar, regardless of
the numeric index chosen at runtime. -/
theorem indexed_write (typed : b.typed = true) (found : b.blocks[i]? = some block)
    {dst : Place} {src : Nat} (write : Op.fill dst src ∈ block.ops)
    (indexed : dst.indexed = true) :
    ∃ ty, b.typeOf dst = some ty ∧ ty.bits = true ∧ b.typeOf (temp src) = some ty := by
  have ok := (typed_block typed found).1 _ write
  simpa [Body.opOK, indexed, Option.any_eq_true] using ok

/-- At the exact point where an index is used, it has been initialized.
This conclusion requires flow evidence in addition to the type declarations. -/
theorem Verified.index_ready {α : Type} {labels : Place → α} {s : Store α}
    (v : Verified b) (ran : Arrives b runBlock (b.start labels) i s)
    (found : b.blocks[i]? = some block) {pre post : List Op} {op : Op}
    (atOp : block.ops = pre ++ op :: post) {index : Nat} (use : index ∈ op.indices) :
    ∃ mid, sequence pre s = some mid ∧ Store.fetch (temp index) mid = some .bits := by
  obtain ⟨mid, next, reached, ok⟩ := v.instruction ran found atOp
  refine ⟨mid, reached, ?_⟩
  unfold execute at ok
  split at ok
  · rename_i all
    have hit := List.all_eq_true.mp all index use
    unfold Store.bits at hit
    cases h : Store.fetch (temp index) mid with
    | none => simp [h] at hit
    | some v => cases v <;> first | rfl | simp [h] at hit
  · contradiction

end Blood.Compiler
