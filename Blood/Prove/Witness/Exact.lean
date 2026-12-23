import Blood.Prove.Witness.Replay

namespace Blood.Prove.Witness

/-- A path specification in mathematical integers. Each named edge must
be active, incident in the specified order and within the vertex bound.
The signed range condition applies to every intermediate sum. -/
def Path (g : Graph) (dst : UInt32) (total : Int) (vertex : UInt32) (weight : Int) :
    List UInt32 → Prop
  | [] => vertex = dst ∧ weight = total
  | i :: rest =>
    i.toNat < g.active ∧ ∃ e, g.edges[i.toNat]? = some e ∧
      e.a.toNat < g.limit ∧ e.b.toNat < g.limit ∧ e.a = vertex ∧
      Fits (weight + e.c.toInt) ∧ Path g dst total e.b (weight + e.c.toInt) rest

/-- The complete certificate obligation. The only vacuous path is the
empty list, which does not impose a node limit. -/
def Certificate (g : Graph) (q : Query) (indices : List UInt32) (total : Int) : Prop :=
  g.active ≤ g.edges.length ∧
  (indices ≠ [] → q.src.toNat < g.limit ∧ q.dst.toNat < g.limit) ∧
  total ≤ q.bound.toInt ∧ Path g q.dst total q.src 0 indices

variable {g : Graph} {q : Query} {i : UInt32} {s t : Cursor} {sum : Int64} {steps : Nat}

/-- One successful edge traversal is exactly a justified addition over ℤ. -/
theorem advance_ok : advance g s i = .ok t ↔
    i.toNat < g.active ∧ ∃ e, g.edges[i.toNat]? = some e ∧ e.a.toNat < g.limit ∧
      e.b.toNat < g.limit ∧ e.a = s.current ∧ e.b = t.current ∧
      t.sum.toInt = s.sum.toInt + e.c.toInt := by
  unfold advance
  by_cases inside : i.toNat < g.active
  · simp only [inside, true_and, ge_iff_le, Nat.not_le.mpr inside, ↓reduceIte]
    cases lookup : g.edges[i.toNat]? with
    | none => simp
    | some e =>
      cases t with
      | mk v w =>
        simp [← checkedAdd_eq]
        split
        · rename_i bad
          rcases bad with h | h
          · simp [Nat.not_lt.mpr h]
          · simp [Nat.not_lt.mpr h]
        · rename_i good
          simp only [not_or, Nat.not_le] at good
          simp only [good.1, good.2, true_and]
          by_cases eq : e.a = s.current
          · cases add : checkedAdd s.sum e.c <;> simp [eq, Cursor.mk.injEq, eq_comm]
          · simp [eq]
  · simp [inside, Nat.le_of_not_gt inside]

private theorem extend {dst : UInt32} {total : Int} {tail : List UInt32} :
    (∃ next, advance g s i = .ok next ∧
      Path g dst total next.current next.sum.toInt tail) ↔
      Path g dst total s.current s.sum.toInt (i :: tail) := by
  rw [Path]
  constructor
  · rintro ⟨next, ok, rest⟩
    obtain ⟨active, e, eq, left, right, src, dest, add⟩ := advance_ok.mp ok
    refine ⟨active, e, eq, left, right, src, ?_, ?_⟩
    · rw [← add]
      exact fits_word _
    · rwa [dest, ← add]
  · rintro ⟨active, e, eq, left, right, src, fits, rest⟩
    let w := Int64.ofInt (s.sum.toInt + e.c.toInt)
    have exactSum : w.toInt = s.sum.toInt + e.c.toInt :=
      Int64.toInt_ofInt.trans (fits_bmod fits)
    refine ⟨⟨e.b, w⟩, advance_ok.mpr ⟨active, e, eq, left, right, src, rfl, exactSum⟩, ?_⟩
    simpa only [exactSum] using rest

/-- The loop accepts exactly the paths with representable prefix sums,
reporting their precise mathematical sum and number of traversed edges. -/
theorem walk_valid {indices : List UInt32} {offset : Nat} :
    walk g q offset s indices = .valid sum steps ↔
      steps = offset + indices.length ∧ sum.toInt ≤ q.bound.toInt ∧
      Path g q.dst sum.toInt s.current s.sum.toInt indices := by
  induction indices generalizing offset s with
  | nil =>
    simp [walk, Path, ← Int64.le_iff_toInt_le, Int64.toInt_inj]
    split
    · rename_i same
      split
      · rename_i gt
        constructor
        · intro bad; contradiction
        · rintro ⟨_, le, _, rfl⟩
          exact absurd le (Int64.not_le.mpr gt)
      · rename_i le
        simp [same]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, Int64.not_lt.mp le, rfl⟩
        · rintro ⟨rfl, _, rfl⟩
          exact ⟨rfl, rfl⟩
    · rename_i other
      simp [other]
  | cons i rest ih =>
    rw [walk, ← extend, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    cases step : advance g s i with
    | error => simp
    | ok next => simp [ih, Nat.add_assoc, Nat.add_comm 1]

/-- Soundness and completeness for a **given** witness. This says nothing
about how a solver searches for witnesses or caches them. -/
theorem replay_valid {indices : List UInt32} :
    replay g q indices = .valid sum steps ↔
      steps = indices.length ∧ Certificate g q indices sum.toInt := by
  by_cases within : g.active ≤ g.edges.length
  · cases indices with
    | nil =>
      simp [replay, Certificate, Path, within, Nat.not_lt.mpr within,
        Int64.lt_iff_toInt_lt]
      split
      · rename_i equal
        split
        · rename_i neg
          simp [equal]
          omega
        · rename_i nonnegative
          simp [equal, ← Int64.toInt_inj]
          omega
      · rename_i notEqual
        simp [notEqual]
    | cons i rest =>
      simp [replay, Certificate, within, Nat.not_lt.mpr within]
      split
      · rename_i bad
        rcases bad with bad | bad
        · simp [Nat.not_lt.mpr bad]
        · simp [Nat.not_lt.mpr bad]
      · rename_i ok
        simp only [not_or, Nat.not_le] at ok
        simp [ok.1, ok.2, walk_valid]
  · simp [replay, Certificate, within, Nat.lt_of_not_ge within]

/-- The Boolean wrapper has exactly the full-domain certificate criterion. -/
theorem check_iff {edges : List Edge} {active : Nat} {indices : List UInt32} :
    check edges active q indices = true ↔
    ∃ total : Int64, Certificate ⟨edges, active, 2^64-1⟩ q indices total.toInt := by
  unfold check
  split
  · rename_i total steps ok
    exact iff_of_true rfl ⟨total, (replay_valid.mp ok).2⟩
  · rename_i err pos reject
    refine iff_of_false (by decide) ?_
    rintro ⟨total, cert⟩
    have accept := replay_valid.mpr (And.intro (rfl : indices.length = _) cert)
    rw [reject] at accept
    contradiction

private theorem cycleResult_valid {v : Verdict} :
    cycleResult v = .valid sum steps ↔ v = .valid sum steps := by
  cases v with
  | valid => rfl
  | reject err => cases err <;> simp [cycleResult]

/-- The accepted indices form a nonempty closed path of strictly negative
cost. Any such path with representable sums passes, whichever edge starts it. -/
theorem cycle_valid {indices : List UInt32} :
    cycle g indices = .valid sum steps ↔
      steps = indices.length ∧ indices ≠ [] ∧
      ∃ v, Certificate g ⟨v, v, -1⟩ indices sum.toInt := by
  constructor
  · intro ok
    unfold cycle at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    obtain ⟨count, valid⟩ := replay_valid.mp (cycleResult_valid.mp ok)
    exact ⟨count, List.cons_ne_nil _ _, _, valid⟩
  · rintro ⟨rfl, nonempty, v, cert⟩
    cases indices with
    | nil => contradiction
    | cons i rest =>
      have path := cert.2.2.2
      rw [Path] at path
      obtain ⟨active, e, found, _, _, src, _⟩ := path
      have equal : e.a = v := src
      simp only [cycle, Nat.not_lt.mpr cert.1, ↓reduceIte, ge_iff_le, Nat.not_le.mpr active,
        found, cycleResult_valid, equal]
      exact replay_valid.mpr ⟨rfl, cert⟩

end Blood.Prove.Witness
