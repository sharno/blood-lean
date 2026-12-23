import Blood.Compiler.Types.Program.Replace

namespace Blood.Compiler.Types.Program
open Prove.Source (Ref)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- A successful read at each index is enough for comprehension
evaluation. No default element is needed for an empty signature. -/
theorem indexed_map {α : Type} {xs : List α} {f : Nat → Option α}
    (ok : ∀ i, i < xs.length → f i = xs[i]?) :
    (List.range xs.length).mapM f = some xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    have first : f 0 = some x := ok 0 (by simp)
    have rest : ∀ i, i < xs.length → (f ∘ Nat.succ) i = xs[i]? :=
      fun i lt => ok (i + 1) (Nat.succ_lt_succ lt)
    rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, List.mapM_map, first, ih rest]
    rfl

/-- Each parameter keeps its own binder at the same position. -/
def formalAt (ps : List (Binder × Nat)) (kids : List Nat) (i : Nat) : Option (Binder × Nat) := do
  let p ← ps[i]?
  let x ← kids[i]?
  return (p.1, x)

theorem make_formals {ps : List (Binder × Nat)} {xs : List Nat}
    (eq : xs.length = ps.length) (r : Nat) :
    (List.range ps.length).mapM (formalAt ps (xs ++ [r])) =
      some ((ps.map Prod.fst).zip xs) := by
  have len : ((ps.map Prod.fst).zip xs).length = ps.length := by simp [eq]
  rw [← len]
  apply indexed_map
  intro i bound
  rw [len] at bound
  have lt : i < xs.length := eq.symm ▸ bound
  simp [formalAt, bound, lt, List.getElem?_append_left lt, List.zip_eq_zipWith,
    List.getElem?_zipWith]

private theorem signatures (lib : Imports) {ps : List (Binder × Nat)} {xs : List Nat}
    (eq : xs.length = ps.length) (result r : Nat) (f : Bool) :
    replace.body.run (meaning lib) (.fn ps result, xs ++ [r], ()) =
      some (Ty.fn ((ps.map Prod.fst).zip xs) r) ∧
    replace.body.run (meaning lib) (.closure ps result f, xs ++ [r], ()) =
      some (Ty.closure ((ps.map Prod.fst).zip xs) r f) := by
  have last : (xs ++ [r])[ps.length]? = some r := by
    rw [← eq, List.getElem?_append_right (Nat.le_refl _)]
    simp
  have args := make_formals eq r
  unfold formalAt at args
  simp only [Option.bind_eq_bind, Option.pure_def] at args
  simp [replace, formals, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval,
    Prove.Source.Typed.Choices.eval, Prove.Source.Typed.Actuals.eval, Prove.Source.Typed.prepend,
    read, ref, Prove.Source.resolve, Ref.get, meaning, unary, binary, literal, select,
    Node.select, tag, invoke, Option.bind_assoc, args, last]

/-- The Blood function takes the arity as a precondition. On that
domain its result is the checked reconstruction, including empty
tuples, zero-argument functions, and repeated children. -/
theorem replace_exact (lib : Imports) (n : Ty) {xs : List Nat}
    (len : xs.length = n.children.length) :
    replace.body.run (meaning lib) (n, xs, ()) = n.withChildren xs := by
  rw [Ty.withChildren, ite_eq_left len]
  cases n <;> try rfl
  all_goals simp only [Ty.children, Ty.layer, Layer.children, List.length_append, List.length_map,
    List.length_cons, List.length_nil, Nat.zero_add] at len
  all_goals try solve | obtain ⟨_, rfl⟩ := List.length_eq_one_iff.mp len; rfl
  case fn ps result =>
    obtain ⟨ys, r, rfl, ok⟩ := Ty.split_signature len
    simpa only [Ty.rebuild, Ty.layer, Layer.label, List.getLast?_concat, List.dropLast_concat,
      Option.map_some] using (signatures lib (ps := ps) ok result r false).1
  case closure ps result f =>
    obtain ⟨ys, r, rfl, ok⟩ := Ty.split_signature len
    simpa only [Ty.rebuild, Ty.layer, Layer.label, List.getLast?_concat, List.dropLast_concat,
      Option.map_some] using (signatures lib (ps := ps) ok result r f).2

end Blood.Compiler.Types.Program
