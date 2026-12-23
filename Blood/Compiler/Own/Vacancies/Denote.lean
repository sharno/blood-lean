import Blood.Compiler.Own.Vacancies.Identity

namespace Blood.Compiler.Own.Vacancies

variable {e : Export} {m : List ValueId} {p q : Nat} {a b : Binding} {s t : Slot}

/-- What the value-numbering pass must ensure at one access. The valuations
of unrelated registers may differ, even at two uses of the same place. -/
def Consistent (m : List ValueId) (ρ : ValueId → Nat) (read : Indices)
    (xs : List (Step Nat)) : Prop :=
  ∀ i v, Step.index i ∈ xs → m[i]? = some v → read i = ρ v

/-- Interpret value names before passing a path to the tree memory model. -/
def evaluate (ρ : ValueId → Nat) : Step ValueId → Step Nat
  | .index v => .index (ρ v)
  | .field i => .field i
  | .payload v i => .payload v i
  | .deref => .deref
  | .unionField i => .unionField i

theorem evaluate_number {xs : List (Step Nat)} {ys : List (Step ValueId)}
    {ρ : ValueId → Nat} {read : Indices} (ok : Consistent m ρ read xs)
    (names : number m xs = some ys) :
    xs.map (Step.denote read) = ys.map (Step.denote id ∘ evaluate ρ) := by
  induction xs generalizing ys with
  | nil => simp_all [number]
  | cons x xs ih =>
    have rest : Consistent m ρ read xs :=
      fun i v h => ok i v (List.mem_cons_of_mem _ h)
    cases x with
    | index i =>
      simp only [number, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at names
      obtain ⟨v, hv, zs, hz, rfl⟩ := names
      simp [Step.denote, evaluate, ok i v List.mem_cons_self hv, ih rest hz]
    | field | payload | deref | unionField =>
      simp only [number, Option.map_eq_map, Option.map_eq_some_iff] at names
      obtain ⟨zs, hz, rfl⟩ := names
      simp [Step.denote, evaluate, ih rest hz]

/-- A positive match identifies the same root and concrete projection chain
under any consistent interpretation of the names at the two instructions.
The converse need not hold, since separate names can evaluate to equal indices. -/
theorem same_location (ok : e.Checked) (ra : e.bindings[p]? = some a)
    (rb : e.bindings[q]? = some b)
    (left : Program.lookup e.bindings e.mapping m p = some s)
    (right : Program.lookup e.bindings e.mapping m q = some s)
    {ρ : ValueId → Nat} {l r : Indices} (validL : Consistent m ρ l a.place.steps)
    (validR : Consistent m ρ r b.place.steps) :
    a.place.root = b.place.root ∧
      a.place.steps.map (Step.denote l) = b.place.steps.map (Step.denote r) := by
  obtain ⟨root, eq⟩ := (slot_identity ok ra rb left right).mp rfl
  obtain ⟨_, _, _, _, hn, _⟩ := lookup_numbered ok ra left
  exact ⟨root, (evaluate_number validL hn).trans
    (evaluate_number validR (eq.symm.trans hn)).symm⟩

end Blood.Compiler.Own.Vacancies
