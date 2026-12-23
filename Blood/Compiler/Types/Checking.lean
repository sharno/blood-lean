import Blood.Compiler.Types.Read

/-! Relating parameter conventions to the checker's read, write and
exact modes, including the early identical-ID shortcut. -/
namespace Blood.Compiler.Types
open Views Walk

/-- Result of the checked comparison. `none` outside this type denotes
exhaustion of the proof model's explicit work budget. -/
inductive Verdict where
  /-- The types agree. -/
  | same
  /-- A visible type mismatch. -/
  | differ
  /-- A required table row is absent. -/
  | malformed
deriving DecidableEq

/-- Turn an equality result into a verdict. -/
def verdict (b : Bool) : Verdict := if b then .same else .differ

/-- Checker relations used by `same_rel`. -/
inductive Rel where
  /-- Read an input value. -/
  | read
  /-- Mutate or consume an input. -/
  | write
  /-- Compare both types as written. -/
  | exact
deriving DecidableEq

/-- A move and an exclusive parameter have the same comparison policy. -/
def Rel.ofBinder : Binder → Rel
  | .view => .read
  | .mut | .move => .write

/-- `Rel.view_rule` in the type checker. -/
def Rel.rule : Rel → Rule
  | .read => .collapse
  | .write => .distinct
  | .exact => .exact

variable {δ : Type} {a : Arena δ} {x y : Nat}

/-- Mathematical meaning of a comparison request. -/
def Related (a : Arena δ) (x y : Nat) : Rule → Prop
  | .collapse => Read a x y
  | .distinct | .exact => a.Same x a y

variable [DecidableEq δ]

/-- Both tip checks precede the comparison. An infinite chain cannot
hide a malformed argument on the other side. -/
def finish (a : Arena δ) : Tip → Tip → Option Verdict
  | .malformed _, _ | _, .malformed _ => some .malformed
  | .cycle, .cycle => some .same
  | .cycle, .base _ | .base _, .cycle => some .differ
  | .base i, .base j => (physical a .stack i j).map verdict

/-- The top-level equality test in a single table. Its exact subroutine
is specified for closed arenas. -/
def compareRoots (a : Arena δ) (x y : Nat) (r : Rule) : Option Verdict :=
  if x = y then some .same
  else if x ≥ a.nodes.length ∨ y ≥ a.nodes.length then some .malformed
  else match r with
    | .collapse => do
      let l ← peel a.nodes x
      let h ← peel a.nodes y
      finish a l h
    | .distinct | .exact => (physical a .stack x y).map verdict

private theorem strict_ok (valid : Closed a.nodes) (small : a.nodes.length ≤ 2^32)
    (left : x < a.nodes.length) (right : y < a.nodes.length) :
    (physical a .stack x y).map verdict = some .same ↔ a.Same x a y := by
  rw [← (physical_exact valid small left right .stack).1]
  cases physical a .stack x y with
  | none => simp
  | some v => cases v <;> decide

private theorem strict_defined (valid : Closed a.nodes) (small : a.nodes.length ≤ 2^32)
    (left : x < a.nodes.length) (right : y < a.nodes.length) :
    (physical a .stack x y).map verdict = some .same ∨
    (physical a .stack x y).map verdict = some .differ := by
  cases h : physical a .stack x y with
  | none => exact False.elim ((physical_exact valid small left right .stack).2.2 h)
  | some v => cases v <;> decide

/-- The result is always a definite verdict with the declared meaning. -/
structure Decides (result : Option Verdict) (p : Prop) : Prop where
  /-- No exhausted budget or malformed case on the admitted domain. -/
  defined : result = some .same ∨ result = some .differ
  /-- An exact characterization of the accepting result. -/
  accepts : result = some .same ↔ p

theorem Decides.rejects {result : Option Verdict} {p : Prop} (ok : Decides result p) :
    result = some .differ ↔ ¬p := by
  rw [← ok.accepts]
  rcases ok.defined with rfl | rfl <;> simp

private theorem read_ok (valid : Closed a.nodes) (small : a.nodes.length ≤ 2^32)
    (left : x < a.nodes.length) (right : y < a.nodes.length) :
    Decides (do let l ← peel a.nodes x; let h ← peel a.nodes y; finish a l h) (Read a x y) := by
  have lx := peel_spec a.nodes x
  have ly := peel_spec a.nodes y
  rcases classify valid left with ⟨i, l⟩ | p <;> rcases classify valid right with ⟨j, h⟩ | q
  · rw [(lx.1 _).mpr l, (ly.1 _).mpr h]
    refine ⟨strict_defined (a := a) valid small l.valid h.valid, ?_⟩
    change (physical a .stack i j).map verdict = some .same ↔ _
    rw [strict_ok valid small l.valid h.valid]
    refine ⟨.finite l h, fun yes => ?_⟩
    cases yes with
    | finite u v eq => cases l.unique u; cases h.unique v; exact eq
    | infinite u _ => exact False.elim (l.finite u)
  · rw [(lx.1 _).mpr l, ly.2.1.mpr q]
    refine ⟨.inr rfl, iff_of_false (by change some Verdict.differ ≠ some .same; decide) ?_⟩
    intro yes
    cases yes with
    | finite _ v _ => exact v.finite q
    | infinite u _ => exact l.finite u
  · rw [lx.2.1.mpr p, (ly.1 _).mpr h]
    refine ⟨.inr rfl, iff_of_false (by change some Verdict.differ ≠ some .same; decide) ?_⟩
    intro yes
    cases yes with
    | finite u _ _ => exact u.finite p
    | infinite _ v => exact h.finite v
  · rw [lx.2.1.mpr p, ly.2.1.mpr q]
    exact ⟨.inl rfl, iff_of_true rfl (.infinite p q)⟩

/-- Every rule is decided completely on any closed arena fitting u32 IDs.
No acyclicity, view nesting limit or interning uniqueness is assumed. -/
theorem compare_correct (valid : Closed a.nodes) (small : a.nodes.length ≤ 2^32)
    (left : x < a.nodes.length) (right : y < a.nodes.length) (r : Rule) :
    Decides (compareRoots a x y r) (Related a x y r) := by
  unfold compareRoots
  split
  next eq =>
    subst y
    refine ⟨.inl rfl, iff_of_true rfl ?_⟩
    cases r with
    | collapse => exact Read.refl valid left
    | distinct | exact => exact Arena.Same.refl a x
  next =>
    rw [ite_eq_right (by omega)]
    cases r with
    | collapse => exact read_ok valid small left right
    | distinct | exact => exact ⟨strict_defined (a := a) valid small left right,
        strict_ok (a := a) valid small left right⟩

end Blood.Compiler.Types
