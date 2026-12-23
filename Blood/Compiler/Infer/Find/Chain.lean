import Blood.Compiler.Infer.Find.Model

namespace Blood.Compiler.Infer

/-- Representatives carry either unsolved constraints or a binding. -/
def Slot.terminal : Slot → Bool
  | .unbound .. | .bound _ => true
  | .link _ => false

/-- A physical root, retaining the slot at that location. -/
def Root (slots : List Slot) (v : Var) : Prop :=
  ∃ s, slots[v.index]? = some s ∧ s.terminal = true

/-- The small-step specification of parent lookup. The intermediate list
contains every visited link in order, excluding the final representative. -/
inductive Chain (slots : List Slot) : Var → List Var → Var → Prop where
  /-- No step at a root. -/
  | here {r} (endAt : Root slots r) : Chain slots r [] r
  /-- Read one parent pointer and continue from its old target. -/
  | via {v p xs r} (edge : slots[v.index]? = some (.link p))
      (tail : Chain slots p xs r) : Chain slots v (v :: xs) r

/-- Every in-bounds variable has a path to a representative. This definition
allows equal ranks or omitted rank data, since lookup never reads ranks. -/
def Forest (slots : List Slot) : Prop :=
  ∀ v : Var, v.index < slots.length → ∃ xs r, Chain slots v xs r

variable {slots : List Slot} {v p r q x : Var} {xs ys : List Var}

theorem Root.not_link (endAt : Root slots v) (edge : slots[v.index]? = some (.link p)) :
    False := by
  obtain ⟨s, hit, terminal⟩ := endAt
  obtain rfl := Option.some.inj (hit.symm.trans edge)
  contradiction

theorem Root.valid (endAt : Root slots v) : v.index < slots.length := by
  obtain ⟨s, hit, _⟩ := endAt
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hit
  exact bound

namespace Chain

theorem root (path : Chain slots v xs r) : Root slots r := by
  induction path with
  | here ok => exact ok
  | via _ _ ih => exact ih

theorem valid (path : Chain slots v xs r) : v.index < slots.length := by
  cases path with
  | here ok => exact ok.valid
  | via hit =>
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hit
    exact bound

theorem unique (first : Chain slots v xs r) (other : Chain slots v ys q) : xs = ys ∧ r = q := by
  induction first generalizing ys q with
  | here ok =>
    cases other with
    | here => exact ⟨rfl, rfl⟩
    | via edge => exact False.elim (ok.not_link edge)
  | via edge _ ih =>
    cases other with
    | here ok => exact False.elim (ok.not_link edge)
    | via hit tail =>
      obtain rfl := Slot.link.inj (Option.some.inj (edge.symm.trans hit))
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

/-- Each visited link starts a suffix reaching the same root. -/
theorem suffix (path : Chain slots v xs r) (member : x ∈ xs) :
    ∃ more, Chain slots x more r ∧ more.length ≤ xs.length ∧ ∃ y, slots[x.index]? = some (.link y) := by
  induction path with
  | here => contradiction
  | via edge tail ih =>
    rcases List.mem_cons.mp member with rfl | inside
    · exact ⟨_, .via edge tail, Nat.le_refl _, _, edge⟩
    · obtain ⟨more, next, le, link⟩ := ih inside
      exact ⟨more, next, Nat.le_succ_of_le le, link⟩

theorem excludes (path : Chain slots v xs r) (ok : Root slots x) : x ∉ xs := by
  intro member
  obtain ⟨_, _, _, _, edge⟩ := path.suffix member
  exact ok.not_link edge

theorem fresh (edge : slots[v.index]? = some (.link p)) (tail : Chain slots p xs r) :
    v ∉ xs := by
  intro seen
  obtain ⟨more, next, le, _⟩ := tail.suffix seen
  obtain ⟨rfl, _⟩ := next.unique (.via edge tail)
  simp at le
  omega

theorem nodup (path : Chain slots v xs r) : xs.Nodup := by
  induction path with
  | here => exact List.nodup_nil
  | via edge tail ih => exact List.nodup_cons.mpr ⟨fresh edge tail, ih⟩

/-- The representative itself also occupies a distinct table position.
This is why a fuel budget of exactly the row count suffices. -/
theorem bound (path : Chain slots v xs r) : xs.length < slots.length := by
  have simple := List.nodup_cons.mpr ⟨path.excludes path.root, path.nodup⟩
  have inside : r :: xs ⊆ (List.range slots.length).map Var.mk := by
    intro a h
    have ok : a.index < slots.length := by
      rcases List.mem_cons.mp h with rfl | mem
      · exact path.root.valid
      · obtain ⟨_, suffixPath, _⟩ := path.suffix mem
        exact suffixPath.valid
    exact List.mem_map.mpr ⟨a.index, List.mem_range.mpr ok, rfl⟩
  change xs.length + 1 ≤ slots.length
  simpa using simple.length_le_of_subset inside

theorem climbs (path : Chain slots v xs r) {n : Nat} (enough : xs.length ≤ n) :
    climb slots n v = r := by
  induction path generalizing n with
  | here ok =>
    obtain ⟨s, hit, term⟩ := ok
    cases n with
    | zero => rfl
    | succ n => cases s <;> simp_all [climb, Slot.terminal]
  | via hit _ ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      rw [climb, hit]
      exact ih (by simpa using enough)

theorem selected (path : Chain slots v xs r) : climb slots slots.length v = r :=
  path.climbs (Nat.le_of_lt path.bound)

end Chain
end Blood.Compiler.Infer
