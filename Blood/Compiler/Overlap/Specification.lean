import Blood.Compiler.Effects

/-! The structural criterion in compiler/ir/place_overlap.blood.
A projection history contains no information about the values of index
registers or the addresses held by borrowed fields. We therefore state
the precise syntactic decision and its separate interpretation below. -/
namespace Blood.Compiler.Overlap

/-- The shared projection vocabulary. Field ordinals are represented
as naturals so the results apply to every machine-sized ordinal. -/
abbrev Key := Step Unit

/-- This is a verdict, including how a possible overlap was detected. -/
inductive Verdict where
  /-- All projected steps agree. -/
  | equal
  /-- One chain ends before the other at their common prefix. -/
  | proper
  /-- The first difference is between distinct structural fields. -/
  | disjoint
  /-- The first difference cannot prove separation. -/
  | unknown
deriving DecidableEq, Repr

/-- A judgment about one position, defined independently of the scan.
Union fields share the same allocation. Index and dereference are
opaque, even when an index temporary would distinguish them. -/
inductive Split : Key → Key → Prop where
  /-- Distinct record or tuple fields. -/
  | field {i j} (ne : i ≠ j) : Split (.field i) (.field j)
  /-- Different variant or payload position. -/
  | payload {v w i j} (ne : (v, i) ≠ (w, j)) : Split (.payload v i) (.payload w j)

/-- Both paths reach a common place, then separate immediately. The
suffixes are arbitrary. No divergence can be skipped. -/
def Apart (a b : List Key) : Prop :=
  ∃ (stem : List Key) (l r : Key) (xs ys : List Key),
    a = stem ++ l :: xs ∧ b = stem ++ r :: ys ∧ Split l r

/-- The test on corresponding steps. -/
def disjoint : Key → Key → Bool
  | .field i, .field j => decide (i ≠ j)
  | .payload v i, .payload w j => decide (v ≠ w) || decide (i ≠ j)
  | .field _, .payload .. | .field _, .unionField _ | .field _, .deref | .field _, .index _ => false
  | .payload .., .field _ | .payload .., .unionField _ | .payload .., .deref
  | .payload .., .index _ => false
  | .unionField _, _ | .deref, _ | .index _, _ => false

/-- First divergence on two paths, without indexing or length arithmetic. -/
def compareSteps : List Key → List Key → Verdict
  | [], [] => .equal
  | [], _ :: _ | _ :: _, [] => .proper
  | x :: xs, y :: ys =>
    if x = y then compareSteps xs ys
    else if disjoint x y then .disjoint else .unknown

/-- Only one of the four outcomes permits the separation of storage. -/
def aliases (a b : List Key) : Bool := decide (compareSteps a b ≠ .disjoint)

variable {x y : Key} {a b : List Key}

theorem Split.ne (d : Split x y) : x ≠ y := by
  intro eq
  cases d with
  | field h => cases eq; exact h rfl
  | payload h => cases eq; exact h rfl

theorem Split.symm (d : Split x y) : Split y x := by
  cases d with
  | field h => exact .field (Ne.symm h)
  | payload h => exact .payload (Ne.symm h)

theorem disjoint_iff : disjoint x y = true ↔ Split x y := by
  constructor
  · cases x <;> cases y <;> simp [disjoint]
    · exact Split.field
    · intro different
      exact Split.payload (by simp; grind)
  · intro h
    cases h with
    | field ne => simp [disjoint, ne]
    | payload ne => simp [disjoint]; grind

theorem compareSteps_cancel (stem a b : List Key) :
    compareSteps (stem ++ a) (stem ++ b) = compareSteps a b := by
  induction stem with
  | nil => rfl
  | cons x rest ih => simp [compareSteps, ih]

theorem apart_iff : compareSteps a b = .disjoint ↔ Apart a b := by
  constructor
  · induction a generalizing b with
    | nil => cases b <;> simp [compareSteps]
    | cons x a ih =>
      cases b with
      | nil => simp [compareSteps]
      | cons y b =>
        rw [compareSteps]
        split
        · rename_i eq
          intro h
          obtain ⟨stem, l, r, xs, ys, ha, hb, pair⟩ := ih h
          exact ⟨x :: stem, l, r, xs, ys, by rw [ha]; rfl, by rw [hb, ← eq]; rfl, pair⟩
        · split
          · rename_i test
            exact fun _ => ⟨[], x, y, a, b, rfl, rfl, disjoint_iff.mp test⟩
          · simp
  · rintro ⟨stem, l, r, xs, ys, rfl, rfl, h⟩
    rw [compareSteps_cancel, compareSteps, ite_eq_right h.ne, ite_eq_left (disjoint_iff.mpr h)]

theorem equal_iff : compareSteps a b = .equal ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [compareSteps]
  | cons x xs ih =>
    cases b with
    | nil => simp [compareSteps]
    | cons y ys =>
      by_cases h : x = y
      · simp [compareSteps, h, ih]
      · simp [compareSteps, h]; split <;> simp

theorem proper_iff :
    compareSteps a b = .proper ↔ (a <+: b ∨ b <+: a) ∧ a ≠ b := by
  induction a generalizing b with
  | nil => cases b <;> simp [compareSteps]
  | cons x xs ih =>
    cases b with
    | nil => simp [compareSteps]
    | cons y ys =>
      by_cases h : x = y
      · simp [compareSteps, h, ih]
      · simp [compareSteps, h, Ne.symm h]; split <;> simp

theorem compareSteps_symm (a b : List Key) : compareSteps a b = compareSteps b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      have same : disjoint x y = disjoint y x :=
        Bool.eq_iff_iff.mpr (disjoint_iff.trans (Iff.trans ⟨Split.symm, Split.symm⟩ disjoint_iff.symm))
      by_cases eq : x = y
      · simp [compareSteps, eq, ih]
      · simp [compareSteps, eq, Ne.symm eq, same]

theorem aliases_iff : aliases a b = true ↔ ¬ Apart a b := by
  simp [aliases, apart_iff]

theorem aliases_false : aliases a b = false ↔ Apart a b := by
  simp [aliases, apart_iff]

theorem prefix_alias (h : a <+: b) : aliases a b = true := by
  by_cases eq : a = b
  · simp [aliases, equal_iff.mpr eq]
  · simp [aliases, proper_iff.mpr ⟨Or.inl h, eq⟩]

end Blood.Compiler.Overlap
