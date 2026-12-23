import Blood.Compiler.Types.Compare

/-! Decode a comparison instruction to a semantic condition on two graph rows. -/
namespace Blood.Compiler.Types

variable {δ : Type} [DecidableEq δ] {a b : List Ty} {x y : Nat} {p q : Ty}

private theorem pairs_eq (pa : a[x]? = some p) (qb : b[y]? = some q)
    (n : Nat) (lp : p.layer.indexed.length = n) (lq : q.layer.indexed.length = n) :
    (List.range n).map (fun i => (Ty.kid a x i, Ty.kid b y i)) =
    p.layer.indexed.zip q.layer.indexed := by
  rw [← List.zip_map']
  have left := Ty.read_kids pa
  have right := Ty.read_kids qb
  rw [lp] at left
  rw [lq] at right
  rw [left, right]

private theorem dispatch (name other : Path → δ) (x y : Nat) (p q : Layer)
    (pairs : Nat → List (Nat × Nat))
    (read : ∀ n, p.indexed.length = n → q.indexed.length = n →
       pairs n = p.indexed.zip q.indexed) :
    (match compareLayer x y .exact p q with
    | .differ => none
    | .same => some []
    | .kid i j _ => some [(i, j)]
    | .kids n => some (pairs n)
    | .nominal n => if p.label name = q.label other then some (pairs n) else none)
    = if p.resolved = true ∧ p.label name = q.label other ∧
        p.children.length = q.children.length then
        some (p.children.zip q.children) else none := by
  cases p <;> cases q <;>
    simp [compareLayer, Layer.label, Layer.children, Layer.resolved]
  all_goals try split <;> first | rfl | contradiction
  all_goals
    simp only [Layer.indexed] at read
    split <;> simp_all [and_assoc] <;> try grind

/-- An exact step checks each observable datum, and then pairs every child,
including repeated ones, with the corresponding child of the other node. -/
theorem expand_eq (name other : Path → δ) (pa : a[x]? = some p) (qb : b[y]? = some q) :
    expand name a x other b y =
      if p.layer.resolved = true ∧ p.layer.label name = q.layer.label other ∧
          p.children.length = q.children.length then
        some (p.children.zip q.children) else none := by
  simp only [expand, step, pa, qb, Option.bind_eq_bind, Option.bind_some]
  exact dispatch name other x y p.layer q.layer _ (pairs_eq pa qb)

/-- The finite obligations discharged by a successful step. -/
theorem expand_iff (name other : Path → δ) (pending : List (Nat × Nat)) :
    expand name a x other b y = some pending ↔
    ∃ p q : Ty, a[x]? = some p ∧ b[y]? = some q ∧ p.layer.resolved = true ∧
      p.layer.label name = q.layer.label other ∧ p.children.length = q.children.length ∧
      p.children.zip q.children = pending := by
  cases pa : a[x]? with
  | none => simp [expand, step, pa]
  | some p =>
    cases qb : b[y]? with
    | none => simp [expand, step, pa, qb]
    | some q =>
      rw [expand_eq name other pa qb]
      simp only [Option.some.injEq]
      split <;> grind

end Blood.Compiler.Types
