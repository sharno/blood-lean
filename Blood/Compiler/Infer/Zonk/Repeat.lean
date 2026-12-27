import Blood.Compiler.Infer.Zonk.Batch

namespace Blood.Compiler.Infer.Zonk
open Fresh.Source (Unsupported Interner)
open Unify (norm norm_fixed Growth History)
open Fresh (Scoped RefersTo Aligned)

variable {ι : Type} {c : Context ι} {s p t : State ι}
  {x y z r : TypeId} {row other : Ty} {stack : List Nat} {i n : Nat} {o : Origin} {v : Var}
  {slot : Slot}
variable {xs ys zs : List Nat} {ns : List Ty} {go : Go ι}
variable {provider : Provider ι}

/-- A syntactically closed type is solved independently of the arena. -/
theorem Closed.solved (closed : Closed ns x) (a : Arena) : Solved ns a x := by
  induction closed with
  | @node x row hit plain _ ih =>
    have fixed := norm_fixed (t := x) ⟨_, hit, plain⟩ a
    exact .node (by rw [fixed]; exact hit) plain ih

private theorem visit_same (live : Live c stack s)
    (each : ∀ j ∈ xs, ∀ p, Live c stack p → ∃ memo,
      go p ⟨j⟩ = some (.ok ⟨j⟩, { p with memo }) ∧ Live c stack { p with memo }) :
    ∃ memo, visit go xs s = some (.ok xs, { s with memo }) := by
  induction xs generalizing s with
  | nil => exact ⟨s.memo, rfl⟩
  | cons i xs loop =>
    obtain ⟨m, head, next⟩ := each i (List.mem_cons_self ..) s live
    obtain ⟨last, rest⟩ := loop next (fun j h => each j (List.mem_cons_of_mem _ h))
    exact ⟨last, by simp only [visit, head, Option.bind_eq_bind, Option.bind_some, rest]; rfl⟩

private theorem unchanged (closed : Closed c.nodes x) (live : Live c stack s)
    (past : History c.nodes c.arena x stack) (enough : c.nodes.length < n + stack.length) :
    ∃ memo, walk c.provider.emit n s x = some (.ok x, { s with memo }) ∧
      Live c stack { s with memo } := by
  induction closed generalizing stack s n with
  | @node x row hit plain children ih =>
    have concrete : Concrete c.nodes x := ⟨_, hit, plain⟩
    have inside := (List.getElem?_eq_some_iff.mp hit).choose
    have valid := walk_correct c n live inside past enough
    cases n with
    | zero => rw [Nat.zero_add] at enough; exact False.elim (Nat.not_lt.mpr past.length enough)
    | succ n =>
      have fixed : s.arena.resolve s.nodes x = (x, s.arena) :=
        (Resolves.concrete (live.growth.keep hit) plain).normal
      obtain ⟨slot, read⟩ := live.stamps.read x.index
      have proof := live.claims read
      have room := Nat.lt_of_lt_of_le inside live.covers
      have original : Closed c.nodes x := .node hit plain children
      have same : ∃ memo, walk c.provider.emit (n+1) s x = some (.ok x, { s with memo }) := by
        simp only [walk, step, fixed, inspect, live.growth.keep hit, Memo.openAt_eq _ room,
          read, Option.map_some, Option.bind_eq_bind, Option.bind_some]
        cases slot with
        | done y =>
          have eq : y = x := Image.stable proof original
          exact ⟨_, by subst y; rfl⟩
        | malformed => exact False.elim proof
        | active => exact False.elim (past.fresh c.body.acyclic proof.1)
        | unresolved v => exact False.elim (Blocked.not_solved proof (original.solved c.arena))
        | fresh =>
          simp only [miss, plain, List.isEmpty_iff]
          split
          · exact ⟨_, rfl⟩
          · have entered := live.enter concrete read
            obtain ⟨last, run⟩ := visit_same (go := walk c.provider.emit n) (xs := row.children)
              entered (fun j h _ opened => ih j h opened (past.child c.body.acyclic hit h)
                (by simpa [Nat.add_assoc, Nat.add_comm 1] using enough))
            simp only [run, Option.bind_eq_bind, Option.bind_some, rebuild, ↓reduceIte]
            exact ⟨_, rfl⟩
      obtain ⟨memo, ran⟩ := same
      obtain ⟨out, post, run, _, result⟩ := valid
      rw [ran] at run
      cases run
      cases result with
      | ok next => exact ⟨memo, ran, next⟩

/-- Even with no free ordinals and an interner that rejects every
request, a closed input succeeds and changes at most the memo. -/
theorem single_closed (valid : Usable provider s) (closed : Closed s.nodes x) :
    ∃ memo, single provider.emit s x = some (.ok x, { s with memo }) ∧
      Usable provider { s with memo } := by
  have fixed := (closed.concrete.resolves s.arena).normal
  obtain ⟨row, hit, plain⟩ := closed.concrete
  simp only [single, singleWith, fixed, hit, plain]
  split
  · exact ⟨_, rfl, valid⟩
  · obtain ⟨memo, ran, next⟩ := unchanged (c := valid.context) (n := s.nodes.length+1)
      closed valid.start (History.empty ..) (Nat.lt_succ_self _)
    exact ⟨_, ran, next.toSafe.usable⟩

/-- Every successful finalization is a fixed point on the next call. -/
theorem single_again (valid : Usable provider s) (inside : x.index < s.nodes.length)
    (first : single provider.emit s x = some (.ok y, p)) :
    ∃ memo, single provider.emit p y = some (.ok y, { p with memo }) ∧
      Usable provider { p with memo } := by
  obtain ⟨out, post, run, _, ok, _, answer⟩ := single_total valid inside
  rw [first] at run
  cases run
  cases answer with
  | done image => exact single_closed ok image.closed

end Blood.Compiler.Infer.Zonk
