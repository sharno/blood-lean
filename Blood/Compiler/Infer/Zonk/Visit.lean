import Blood.Compiler.Infer.Zonk.Report

namespace Blood.Compiler.Infer.Zonk
open Fresh.Source (Unsupported Interner)
open Unify (norm norm_fixed Growth History)
open Fresh (Scoped RefersTo Aligned)

variable {ι : Type} {c : Context ι} {s p t : State ι}
  {x y z r : TypeId} {row other : Ty} {stack : List Nat} {i n : Nat} {o : Origin} {v : Var}
  {slot : Slot}
variable {xs ys zs : List Nat} {ns : List Ty} {go : Go ι}

/-- Every input child has exactly one corresponding output. -/
structure Images (c : Context ι) (xs : List Nat) (ns : List Ty) (ys : List Nat) : Prop where
  /-- A rebuilt constructor has the same arity. -/
  size : xs.length = ys.length
  /-- Pairs have the same order as physical child access. -/
  each : ∀ p ∈ pairs xs ys, Image c.nodes c.arena ns p.left p.right

/-- A blocked child preceded only by solvable children. -/
def First (c : Context ι) (xs : List Nat) (v : Var) : Prop :=
  ∃ pre i post, xs = pre ++ i :: post ∧
    (∀ j ∈ pre, Solved c.nodes c.arena ⟨j⟩) ∧ Blocked c.nodes c.arena ⟨i⟩ v

theorem Images.cons (image : Image c.nodes c.arena ns x y) (rest : Images c xs ns ys) :
    Images c (x.index :: xs) ns (y.index :: ys) := by
  refine ⟨congrArg Nat.succ rest.size, ?_⟩
  intro pair mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact image
  · exact rest.each _ tail

theorem Images.grow {a b : Arena} {more : List Ty} (images : Images c xs ns ys)
    (growth : Growth ns more a b) : Images c xs more ys :=
  ⟨images.size, fun p h => (images.each p h).grow growth⟩

theorem Images.in_range (imgs : Images c xs ns ys) (j : Nat) (mem : j ∈ ys) :
    j < ns.length := by
  obtain ⟨pair, hit, rfl⟩ := paired_right imgs.size mem
  obtain ⟨_, found, _⟩ := (imgs.each _ hit).closed.concrete
  exact (List.getElem?_eq_some_iff.mp found).choose

theorem First.here (blocked : Blocked c.nodes c.arena x v) :
    First c (x.index :: xs) v :=
  ⟨[], _, xs, rfl, fun _ h => False.elim (List.not_mem_nil h), blocked⟩

theorem First.cons (solved : Solved c.nodes c.arena x) (rest : First c xs v) :
    First c (x.index :: xs) v := by
  obtain ⟨pre, i, post, rfl, earlier, blocked⟩ := rest
  refine ⟨x.index :: pre, i, post, rfl, ?_, blocked⟩
  intro j h
  rcases List.mem_cons.mp h with rfl | mem
  · exact solved
  · exact earlier j mem

/-- The depth bound is consumed at the parent. A sibling receives the
same depth budget and sees all previous successful changes. -/
theorem Correct.visit (ih : Correct c n go) (live : Live c stack s)
    (bound : c.nodes.length < n + stack.length)
    (children : ∀ j ∈ xs, j < c.nodes.length ∧ History c.nodes c.arena ⟨j⟩ stack) :
    Returns c stack s (Images c xs) (First c xs) (Zonk.visit go xs s) := by
  induction xs generalizing s with
  | nil =>
    exact ⟨.ok [], s, rfl, .refl _, .ok live ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩⟩
  | cons i xs loop =>
    obtain ⟨valid, past⟩ := children i (List.mem_cons_self ..)
    obtain ⟨out, p, one, change, result⟩ := ih live valid past bound
    rw [Zonk.visit, one]
    cases result with
    | unresolved active bad origin =>
      exact ⟨_, _, rfl, change, .unresolved active (.here bad) origin⟩
    | refused safe cause => exact ⟨_, _, rfl, change, .refused safe cause⟩
    | @ok _ y active image =>
      obtain ⟨last, t, rest, more, report⟩ :=
        loop active (fun j h => children j (List.mem_cons_of_mem i h))
      simp only [Option.bind_eq_bind, Option.bind_some, rest]
      have total := change.trans more
      cases report with
      | unresolved opened bad origin =>
        exact ⟨_, _, rfl, total, .unresolved opened (.cons image.solved bad) origin⟩
      | refused safe cause => exact ⟨_, _, rfl, total, .refused safe cause⟩
      | @ok _ ys opened imgs =>
        exact ⟨.ok (y.index :: ys), _, rfl, total,
          .ok opened (.cons (image.grow more.growth) imgs)⟩

end Blood.Compiler.Infer.Zonk
