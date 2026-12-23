import Blood.Compiler.Infer.Find.Chain

namespace Blood.Compiler.Infer
variable {slots after : List Slot} {v r u q : Var} {xs ys : List Var}

namespace Chain

/-- Rows outside a chain never influence that lookup. -/
theorem transport (path : Chain slots v xs r)
    (same : ∀ z ∈ r :: xs, after[z.index]? = slots[z.index]?) : Chain after v xs r := by
  induction path with
  | @here r ok =>
    obtain ⟨s, hit, endAt⟩ := ok
    exact .here ⟨s, (same r (by simp)).trans hit, endAt⟩
  | @via v p ps r edge _ ih =>
    refine .via ((same v (by simp)).trans edge) (ih ?_)
    intro z mem
    exact same z (by simp at mem ⊢; grind)

theorem nonroot {p : Var} (edge : slots[v.index]? = some (.link p))
    (tail : Chain slots p xs r) : v ≠ r := by
  rintro rfl
  exact tail.root.not_link edge

/-- Compression redirects precisely the old path. Every other slot,
including the representative itself, is unchanged. -/
theorem compress_at (path : Chain slots v xs r) {n : Nat} (enough : xs.length ≤ n)
    (u : Var) :
    (compress r n v slots)[u.index]? =
      if u ∈ xs then some (.link r) else slots[u.index]? := by
  induction n generalizing slots v xs with
  | zero =>
    cases path with
    | here => simp [compress]
    | via => simp at enough
  | succ n ih =>
    cases path with
    | here => simp [compress]
    | @via _ p ps _ edge tail =>
      have ne := nonroot edge tail
      have fresh := Chain.fresh edge tail
      have within := (Chain.via edge tail).valid
      have eq : (if p = r then slots else slots.set v.index (.link r)) =
          slots.set v.index (.link r) := by
        split
        · subst p
          obtain ⟨hi, ok⟩ := List.getElem?_eq_some_iff.mp edge
          rw [← ok, List.set_getElem_self hi]
        · rfl
      have keep : Chain (slots.set v.index (.link r)) p ps r := by
        apply tail.transport
        intro z mem
        apply List.getElem?_set_ne
        intro same
        have ev : v = z := by cases v; cases z; simp_all
        subst z
        simp [ne, fresh] at mem
      rw [compress, ite_eq_right ne, edge]
      simp only [eq]
      rw [ih keep (by simpa using enough)]
      by_cases same : u = v
      · subst u
        simp [List.getElem?_set_self within]
      · have diff : v.index ≠ u.index := by
          intro e
          exact same (by cases u; cases v; simp_all)
        simp [List.getElem?_set_ne diff, same]

/-- A direct edge to a representative can replace an arbitrary suffix.
Even a path from another starting point keeps its own endpoint. -/
theorem redirects (path : Chain slots v xs r)
    (update : ∀ z : Var, after[z.index]? =
      if z ∈ xs then some (.link r) else slots[z.index]?)
    (other : Chain slots u ys q) :
    ∃ zs, Chain after u zs q ∧ zs.length ≤ ys.length := by
  induction other with
  | @here q ok =>
    obtain ⟨s, hit, final⟩ := ok
    have same := update q
    rw [ite_eq_right (path.excludes ⟨s, hit, final⟩), hit] at same
    exact ⟨[], .here ⟨s, same, final⟩, Nat.le_refl _⟩
  | @via u p ps q edge tail ih =>
    by_cases onPath : u ∈ xs
    · obtain ⟨_, suffixPath, _⟩ := path.suffix onPath
      have same := (suffixPath.unique (.via edge tail)).2
      subst q
      obtain ⟨s, hit, terminal⟩ := path.root
      have last := update r
      rw [ite_eq_right (path.excludes path.root), hit] at last
      exact ⟨[u], .via ((update u).trans (ite_eq_left onPath))
        (.here ⟨s, last, terminal⟩), Nat.succ_le_succ (Nat.zero_le _)⟩
    · obtain ⟨zs, rest, len⟩ := ih
      have first := update u
      rw [ite_eq_right onPath, edge] at first
      exact ⟨u :: zs, .via first rest, Nat.succ_le_succ len⟩

end Chain

variable {t : Table}

theorem Table.lookup (path : Chain t.rows.slots v xs r) :
    (t.find v).1 = r := by rw [Table.find_root, path.selected]

/-- The read-only branch is represented by an empty update set. -/
theorem Table.changed (path : Chain t.rows.slots v xs r) (u : Var) :
    (t.find v).2.rows.slots[u.index]? =
      if t.marks.isEmpty && decide (u ∈ xs) then some (.link r) else t.rows.slots[u.index]? := by
  by_cases h : t.marks = []
  · simpa [Table.find, h, path.selected] using path.compress_at (Nat.le_of_lt path.bound) u
  · simp [Table.find, h]

/-- Lookup preserves every previously defined representative, even for
a path that enters the compressed path part way along. -/
theorem Table.preserves (path : Chain t.rows.slots v xs r)
    (other : Chain t.rows.slots u ys q) :
    ∃ zs, Chain (t.find v).2.rows.slots u zs q ∧ zs.length ≤ ys.length := by
  by_cases h : t.marks = []
  · apply path.redirects _ other
    intro z
    simpa [h] using Table.changed path z
  · rw [Table.find_marked h]
    exact ⟨ys, other, Nat.le_refl _⟩

theorem Forest.preserved (valid : Forest t.rows.slots) {v : Var} (hv : v.index < t.rows.slots.length) :
    Forest (t.find v).2.rows.slots := by
  obtain ⟨xs, r, path⟩ := valid v hv
  intro u hu
  rw [(t.find_shape v).1] at hu
  obtain ⟨ys, q, other⟩ := valid u hu
  obtain ⟨zs, kept, _⟩ := Table.preserves path other
  exact ⟨zs, q, kept⟩

/-- All old lookups return the same representative after this lookup. -/
theorem Forest.same_roots (valid : Forest t.rows.slots)
    (hv : v.index < t.rows.slots.length) (hu : u.index < t.rows.slots.length) :
    ((t.find v).2.find u).1 = (t.find u).1 := by
  obtain ⟨_, _, path⟩ := valid v hv
  obtain ⟨_, _, other⟩ := valid u hu
  obtain ⟨_, kept, _⟩ := Table.preserves path other
  exact (Table.lookup kept).trans (Table.lookup other).symm

end Blood.Compiler.Infer
