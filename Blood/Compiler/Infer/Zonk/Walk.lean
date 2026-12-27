import Blood.Compiler.Infer.Zonk.Leaves

namespace Blood.Compiler.Infer.Zonk
open Fresh.Source (Unsupported Interner)
open Unify (norm norm_fixed Growth History)
open Fresh (Scoped RefersTo Aligned)

variable {ι : Type} {c : Context ι} {s p t : State ι}
  {x y z r : TypeId} {row other : Ty} {stack : List Nat} {i n : Nat} {o : Origin} {v : Var}
  {slot : Slot}
variable {xs ys zs : List Nat} {ns : List Ty} {go : Go ι}

/-- A miss visits each child in order with one more ancestor. The
well-founded dependency relation covers both edges and substitutions. -/
theorem Correct.miss (ih : Correct c n go) (live : Live c stack s)
    (fresh : s.memo.read r.index = some .fresh) (head : Resolves c.nodes c.arena r r)
    (hit : c.nodes[r.index]? = some row)
    (path : Concrete c.nodes r → History c.nodes c.arena r stack)
    (bound : c.nodes.length < n + 1 + stack.length) :
    Closes c stack s r (Zonk.miss c.provider.emit go s r row) := by
  cases plain : variableOf row with
  | some v =>
    rw [variableOf_iff.mp plain] at hit ⊢
    exact live.unbound head hit
  | none =>
    have concrete : Concrete c.nodes r := ⟨row, hit, plain⟩
    rw [Zonk.miss, plain]
    simp only [List.isEmpty_iff]
    split
    next empty => exact live.leaf hit plain empty
    next =>
      have start := live.enter concrete fresh
      obtain ⟨out, p, run, change, report⟩ :=
        ih.visit (xs := row.children) start (by simpa [Nat.add_assoc, Nat.add_comm 1] using bound)
          fun j mem => ⟨c.body.scope _ (List.mem_of_getElem? hit) j mem,
            (path concrete).child c.body.acyclic hit mem⟩
      have total := (Change.cache s _).trans change
      rw [run, Option.bind_eq_bind, Option.bind_some]
      cases report with
      | ok opened imgs => exact Returns.prior total (imgs.rebuild opened hit plain)
      | refused safe cause => exact ⟨_, _, rfl, total, .refused safe cause⟩
      | @unresolved _ v o opened failure origin =>
        obtain ⟨pre, i, post, order, earlier, bad⟩ := failure
        have blocked : Blocked c.nodes c.arena r v :=
          .child (by rw [norm_fixed concrete]; exact hit) plain order earlier bad
        have marked := opened.release.leave (slot := .unresolved v) head.output blocked (by nofun)
        exact ⟨_, _, rfl, total.trans (.cache _ _), .unresolved marked blocked origin⟩

/-- A cache hit cannot spuriously report a cycle. Genuine active
keys are ancestors and a valid resolved head cannot be one. -/
theorem Correct.inspect (ih : Correct c n go) (live : Live c stack s)
    (head : Resolves c.nodes c.arena r r)
    (path : Concrete c.nodes r → History c.nodes c.arena r stack)
    (bound : c.nodes.length < n + 1 + stack.length) :
    Closes c stack s r (Zonk.inspect c.provider.emit go s r) := by
  have hit := List.getElem?_eq_getElem head.output
  have inside := Nat.lt_of_lt_of_le head.output live.covers
  obtain ⟨slot, read⟩ := live.stamps.read r.index
  have claim := live.claims read
  simp only [Zonk.inspect, live.growth.keep hit, Memo.openAt_eq _ inside, read, Option.map_some,
    Option.bind_eq_bind, Option.bind_some]
  cases slot with
  | fresh => exact ih.miss live read head hit path bound
  | malformed => exact False.elim claim
  | active => exact False.elim ((path claim.2).fresh c.body.acyclic claim.1)
  | done y => exact ⟨_, _, rfl, .refl _, .ok live claim⟩
  | unresolved v =>
    obtain ⟨o, origin, actual, _⟩ := original (c := c) (x := r) (v := v) claim live.same
    simp only [actual]
    exact ⟨_, _, rfl, .refl _, .unresolved live claim origin⟩

theorem Correct.step (ih : Correct c n go) : Correct c (n+1) (Zonk.step c.provider.emit go) := by
  intro s x stack live valid past bound
  have head : Resolves c.nodes c.arena x (norm c.nodes c.arena x) :=
    (c.body.ready.idempotent valid).1
  have eq := live.body.ready.resolve_equiv x
  have fixed : norm c.nodes c.arena (norm c.nodes c.arena x) = norm c.nodes c.arena x :=
    by rw [norm, head.normal]
  change Closes c stack s x (Zonk.inspect _ go
    { s with arena := (s.arena.resolve s.nodes x).2 } (norm s.nodes s.arena x))
  rw [live.growth.heads]
  exact Returns.prior (Change.lookup live.body.ready eq)
    ((ih.inspect (live.compress eq) head.fixed (past.head head) bound).alias fixed.symm)

/-- The depth budget measures nesting in the original graph. Neither
the number of siblings nor interning new rows consumes that budget. -/
theorem walk_correct (c : Context ι) (n : Nat) : Correct c n (walk c.provider.emit n) := by
  induction n with
  | zero =>
    intro s x stack live valid past bound
    rw [Nat.zero_add] at bound
    exact False.elim (Nat.not_lt.mpr past.length bound)
  | succ n ih => exact ih.step

theorem walk_total (live : Live c [] s) (valid : x.index < c.nodes.length) :
    Closes c [] s x (walk c.provider.emit (c.nodes.length + 1) s x) :=
  walk_correct c _ live valid (History.empty ..) (Nat.lt_succ_self _)

end Blood.Compiler.Infer.Zonk
