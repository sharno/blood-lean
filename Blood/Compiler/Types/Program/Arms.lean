import Blood.Compiler.Types.Program.Dispatch

namespace Blood.Compiler.Types.Program
open Prove.Source (Environment Ref)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

/-- Everything visible to ty_step once the argument rows are present. -/
abbrev inputs (a b : List Ty) (x y : Nat) (r : Rule) : Environment Value stepScope :=
  (decide (.collapse = r), y, x, a, x, b, y, r, ())

/-- A helper result from a child-free node is always immediate. -/
def leafFlag (p : Ty) : Bool :=
  match p.layer with
  | .atom _ => true
  | .single .. | .view _ | .group .. | .nominal .. | .infer _ => false

theorem leaf_exact (p : Ty) (lib : Imports) :
    leaf.body.run (meaning lib) (p, ()) = some (leafFlag p) := by
  cases p <;> rfl

/-- Only the imported functions that ty_step may invoke. -/
structure Ready (lib : Imports) : Prop where
  /-- Binder comparison resolves to the proved result. -/
  binders : ∀ ps qs, lib.binders ps qs = some (decide (ps.map Prod.fst = qs.map Prod.fst))
  /-- Exact leaf predicate. -/
  leaf : ∀ p, lib.leaf p = some (leafFlag p)

variable {lib : Imports} {a b : List Ty} {x y : Nat} {r : Rule}

/-- Interpret the complete ordered dispatch on two table rows. -/
def dispatch (lib : Imports) (a b : List Ty) (x y : Nat) (r : Rule) (p q : Ty) : Option Answer :=
  arms.eval (meaning lib) (p, q) (inputs a b x y r)

private theorem last (ok : Ready lib) {p q : Ty}
    (simple : p.layer.resolved = true ∧ leafFlag p = true ∧ leafFlag q = true ∨
      p.layer.resolved = false ∧ q.layer.resolved = false) :
    fallback.eval (meaning lib) (p, q) (inputs a b x y r) =
      some (compareLayer x y r p.layer q.layer) := by
  simp [fallback, Prove.Source.Typed.Choices.eval, Prove.Source.Typed.Term.eval,
    Prove.Source.Typed.Actuals.eval, Prove.Source.Typed.prepend, read, ref,
    Prove.Source.resolve, Ref.get, meaning, literal, binary, select, Node.select,
    invoke, ok.leaf]
  have tagEq : p = q ↔ p.layer = q.layer := by
    refine ⟨congrArg Ty.layer, fun e => ?_⟩
    exact Ty.ext (by rw [e]) (by rw [Ty.children, Ty.children, e])
  simp only [tagEq, leafFlag] at *
  rcases simple with ⟨_, l, h⟩ | ⟨u, v⟩
  · cases pl : p.layer <;> simp [pl] at l
    cases ql : q.layer <;> simp [ql] at h
    simp [compareLayer]
    split <;> simp_all
  · cases pl : p.layer <;> simp [pl, Layer.resolved] at u
    cases ql : q.layer <;> simp [ql, Layer.resolved] at v
    simp [compareLayer]
    split <;> simp_all

theorem dispatch_exact (ok : Ready lib) (p q : Ty) :
    dispatch lib a b x y r p q = some (compareLayer x y r p.layer q.layer) := by
  cases p <;> cases q <;> try rfl
  all_goals try solve | cases r <;> rfl
  all_goals try solve | apply last ok; simp [leafFlag, Ty.layer, Layer.resolved]
  case named.named _ _ xs _ _ ys =>
    change (if decide (xs.length = ys.length) then some (Answer.nominal xs.length)
      else some .differ) = _
    simp [compareLayer, Ty.layer, apply_ite some]
  case variant.variant _ _ i _ _ j =>
    change (if decide (i = j) then some (Answer.nominal 0) else some .differ) = _
    simp [compareLayer, Ty.layer, apply_ite some]
  case tuple.tuple xs ys =>
    change (if decide (xs.length = ys.length) then some (Answer.kids xs.length)
      else some .differ) = _
    simp [compareLayer, Ty.layer, apply_ite some]
  case array.array n i m j =>
    change (if decide (n = m) then some (Answer.kid i j .exact) else some .differ) = _
    simp [compareLayer, Ty.layer, apply_ite some]
  case simd.simd i n j m =>
    change (if decide (n = m) then some (Answer.kid i j .exact) else some .differ) = _
    simp [compareLayer, Ty.layer, apply_ite some]
  case fn.fn ps _ qs _ =>
    change ((lib.binders ps qs).bind fun b =>
      if b then some (Answer.kids (ps.length + 1)) else some .differ) = _
    rw [ok.binders]
    by_cases h : ps.map Prod.fst = qs.map Prod.fst
    · have len : ps.length = qs.length := by simpa using congrArg List.length h
      simp [compareLayer, Ty.layer, h, len]
    · simp [compareLayer, Ty.layer, h]
  case closure.closure ps _ f qs _ g =>
    change ((if decide (f = g) then lib.binders ps qs else some (decide (f = g))).bind fun b =>
      if b then some (Answer.kids (ps.length + 1)) else some .differ) = _
    rw [ok.binders]
    by_cases same : f = g
    case neg => simp [compareLayer, Ty.layer, same]
    by_cases h : ps.map Prod.fst = qs.map Prod.fst
    · have len : ps.length = qs.length := by simpa using congrArg List.length h
      simp [compareLayer, Ty.layer, same, h, len]
    · simp [compareLayer, Ty.layer, same, h]

end Blood.Compiler.Types.Program
