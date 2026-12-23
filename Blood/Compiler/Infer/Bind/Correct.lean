import Blood.Compiler.Infer.Bind.Spec
import Blood.Compiler.Infer.Union.Correct

namespace Blood.Compiler.Infer

variable {nodes : List Ty} {a b c : Arena} {x v r l : Var} {k kl kr : Constraint}
  {t u y z : TypeId} {o : Origin} {row : Ty}

theorem Resolves.infer (head : Resolves nodes a t u) (hit : nodes[u.index]? = some (.infer x.index)) :
    ∃ constraint, Free a x x constraint := by
  cases head with
  | concrete row plain | bound _ _ _ row plain =>
    exact False.elim (Concrete.ne ⟨_, row, plain⟩ hit)
  | @unbound _ _ q _ o k _ path slot _ back =>
    have eq : q = x := congrArg Var.mk (Ty.infer.inj (Option.some.inj (back.symm.trans hit)))
    subst q
    exact ⟨k, [], o, .here path.root, slot⟩

namespace Occurs.State
variable {scratch : Scratch}

/-- All outcomes of the queue search preserve the old partition. Only
a negative answer allows a slot write, and then only on its designated root. -/
theorem concrete_correct (valid : Ready nodes a) (ranks : Ranked a) (ok : scratch.Valid)
    (same : Equivalent a b) (free : Free a r r k) (head : Resolves nodes a t u)
    (plain : Concrete nodes u) :
    ∃ out, (do
      let (found, post) ← occurs ⟨b, scratch⟩ nodes r u
      return post.finish r u found) = some out ∧ BindSpec nodes ⟨a, scratch⟩ r k t out := by
  have ready := valid.equivalent same
  have here := free.transport same
  obtain ⟨found, post, run, answer, _⟩ := Occurs.correct ready ok here.inside u
  have test : found = true ↔ Mentions nodes a r u := by
    have yes := answer.iff_contains.trans (Graph.contains_iff ready)
    change found = true ↔ Mentions nodes b (b.lookup r).1 u at yes
    rw [here.lookup.1] at yes
    exact yes.trans (same.mentions valid)
  have kept := same.trans answer.same
  have atEnd := free.transport kept
  rw [run]
  refine ⟨post.finish r u found, rfl, ?_⟩
  cases found with
  | true =>
    exact ⟨.cycle head plain (test.mp rfl) kept, kept.edits.weaken (by decide), answer.valid⟩
  | false =>
    have assigned := Arena.installs (ranks.equivalent valid.forest kept) atEnd u
    exact ⟨.bound head plain (fun h => Bool.false_ne_true (test.mpr h)) (assigned.prepend kept),
      (kept.thenEdits (post.arena.install_edits r u)).weaken (by decide), answer.valid⟩

theorem head_correct (valid : Ready nodes a) (ranks : Ranked a) (ok : scratch.Valid)
    (same : Equivalent a b) (free : Free a r r k) (head : Resolves nodes a t u) :
    ∃ out, bindHead ⟨b, scratch⟩ nodes r u = some out ∧ BindSpec nodes ⟨a, scratch⟩ r k t out := by
  have inside := head.output
  have hit := List.getElem?_eq_getElem inside
  rw [bindHead, hit]
  simp only
  cases var : variableOf nodes[u.index] with
  | none => exact concrete_correct valid ranks ok same free head ⟨_, hit, var⟩
  | some x =>
    rw [variableOf_iff.mp var] at hit
    obtain ⟨kind, other⟩ := head.infer hit
    have proof := Arena.union_correct (valid.equivalent same) (ranks.equivalent valid.forest same)
      (free.transport same) (other.transport same)
    exact ⟨_, rfl, .merge head hit other (UnionSpec.prepend same proof),
      same.thenEdits (b.union_edits r x), ok⟩

/-- Every call on a free class completes, including a concrete type
with cycles or an argument outside the body. Only a finite number of
child occurrences and inference rows determine the loop budgets. -/
theorem bind_correct (valid : Ready nodes a) (ranks : Ranked a) (ok : scratch.Valid)
    (free : Free a v r k) (ty : TypeId) :
    ∃ out, bindVar ⟨a, scratch⟩ nodes v ty = some out ∧ BindSpec nodes ⟨a, scratch⟩ r k ty out := by
  obtain ⟨root, same⟩ := free.lookup
  simp only [bindVar, root]
  by_cases inRange : ty.index < nodes.length
  · have head := (valid.idempotent inRange).1
    have kept := same.trans ((valid.equivalent same).resolve_equiv ty)
    rw [same.resolve valid ty]
    exact head_correct valid ranks ok kept free.root head
  · have out := Nat.le_of_not_gt inRange
    rw [Arena.resolve_missing _ out]
    simp only [bindHead, List.getElem?_eq_none out, Arena.name, same.tys]
    exact ⟨_, rfl, .missing out same, same.edits.weaken (by decide), ok⟩

end Occurs.State
end Blood.Compiler.Infer
