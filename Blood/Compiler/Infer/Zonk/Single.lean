import Blood.Compiler.Infer.Zonk.Public

namespace Blood.Compiler.Infer.Zonk
open Fresh.Source (Unsupported Interner)
open Unify (norm norm_fixed Growth History)
open Fresh (Scoped RefersTo Aligned)

variable {ι : Type} {c : Context ι} {s p t : State ι}
  {x y z r : TypeId} {row other : Ty} {stack : List Nat} {i n : Nat} {o : Origin} {v : Var}
  {slot : Slot}
variable {xs ys zs : List Nat} {ns : List Ty} {go : Go ι}
variable {provider : Provider ι}

/-- The fast path can preserve the original scratch area, even when
its last generation has no relation to the current substitution. -/
theorem Usable.compress {a : Arena} (valid : Usable provider s)
    (same : Equivalent s.arena a) : Usable provider { s with arena := a } :=
  ⟨valid.body.equivalent same, valid.index, valid.memo⟩

theorem Usable.start (valid : Usable provider s) :
    Live valid.context [] { s with memo := s.memo.start s.nodes.length } :=
  Live.start valid.context valid.index valid.memo

/-- All three paths of the single-root API give the same semantic
guarantee. A valid caller does not need to supply recursion fuel. -/
theorem single_total (valid : Usable provider s) (inside : x.index < s.nodes.length) :
    Finishes valid.context s (Decision valid.context x) (single provider.emit s x) := by
  let r := norm s.nodes s.arena x
  let a := (s.arena.resolve s.nodes x).2
  let current := { s with arena := a }
  have head : Resolves s.nodes s.arena x r := (valid.body.ready.idempotent inside).1
  have same : Equivalent s.arena a := valid.body.ready.resolve_equiv x
  have change : Change s current := Change.lookup valid.body.ready same
  have ok : Usable provider current := valid.compress same
  have inRange := head.output
  have size : current.nodes.length ≤ 2 * valid.context.nodes.length := by
    change s.nodes.length ≤ 2 * s.nodes.length
    omega
  have hit := List.getElem?_eq_getElem inRange
  have fixed : norm s.nodes s.arena r = r := by rw [norm, head.normal]
  have redirect : norm valid.context.nodes valid.context.arena x =
      norm valid.context.nodes valid.context.arena r := fixed.symm
  unfold single singleWith
  simp only [show (s.arena.resolve s.nodes x) = (r, a) from rfl, hit]
  cases var : variableOf s.nodes[r.index] with
  | some v =>
    rw [variableOf_iff.mp var] at hit
    have bad := (blocked_root (c := valid.context) head.fixed hit).at_head redirect
    obtain ⟨o, origin, _, err⟩ := original (c := valid.context) bad same
    simp only [err]
    exact ⟨_, current, rfl, change, ok, size, .blocked bad origin⟩
  | none =>
    simp only [List.isEmpty_iff]
    split
    next leaf =>
      have image := image_leaf (c := valid.context) (s := current) change.growth hit var leaf
      exact ⟨_, current, rfl, change, ok, size, .done (image.at_head redirect)⟩
    next =>
      have live := valid.start.compress same
      obtain ⟨out, p, ran, more, report⟩ :=
        (walk_total (x := r) live head.output).alias (x := x) redirect
      exact ⟨out, p, ran, (change.trans (.cache _ _)).trans more,
        report.safe.usable, report.bound, report.decision⟩

/-- A one-past-end or larger input is rejected without allocating
a generation or changing any caller state. -/
theorem single_missing (emit : Interner ι) (outside : s.nodes.length ≤ x.index) :
    single emit s x = some (.error .malformed, s) := by
  simp only [single, singleWith, Arena.resolve_missing _ outside, List.getElem?_eq_none outside]

end Blood.Compiler.Infer.Zonk
