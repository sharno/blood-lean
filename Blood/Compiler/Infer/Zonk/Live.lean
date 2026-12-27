import Blood.Compiler.Infer.Zonk.Budget

namespace Blood.Compiler.Infer.Zonk
open Fresh.Source (Unsupported Interner)
open Unify (norm norm_fixed Growth History)
open Fresh (Scoped RefersTo Aligned)

variable {ι : Type} {c : Context ι} {s p t : State ι}
  {x y z r : TypeId} {row other : Ty} {stack : List Nat} {i n : Nat} {o : Origin} {v : Var}
  {slot : Slot}

/-- A live entry states a fact about the frozen input. The output
ID in a successful result may have been created earlier in this run.
Only concrete ancestors can own active slots. -/
def Claim (c : Context ι) (ns : List Ty) (stack : List Nat) (i : Nat) : Slot → Prop
  | .fresh => True
  | .active => i ∈ stack ∧ Concrete c.nodes ⟨i⟩
  | .done y => Image c.nodes c.arena ns ⟨i⟩ y
  | .unresolved v => Blocked c.nodes c.arena ⟨i⟩ v
  | .malformed => False

/-- Every visible entry is justified. Stale values are unrestricted. -/
structure Live (c : Context ι) (stack : List Nat) (s : State ι)
    (pending : Nat := stack.length) : Prop extends Safe c s where
  /-- The walk only publishes statements about the current substitution. -/
  claims : ∀ {i slot}, s.memo.read i = some slot → Claim c s.nodes stack i slot
  /-- Every active frame reserves one possible append. Interning
  consumes that reservation immediately before the final slot write. -/
  budget : s.nodes.length + pending ≤ c.nodes.length + s.memo.visits c.nodes.length

theorem Live.limit {k : Nat} (live : Live c stack s k) :
    s.nodes.length + k ≤ 2 * c.nodes.length := by
  have h := live.budget
  have cap := s.memo.visits_le c.nodes.length
  omega

theorem Live.release (live : Live c (i :: stack) s) : Live c (i :: stack) s stack.length :=
  ⟨live.toSafe, live.claims, Nat.le_trans (Nat.add_le_add_left (Nat.le_succ _) _) live.budget⟩

theorem Live.start (c : Context ι) {ix : ι} (ok : c.provider.valid c.nodes ix)
    {m : Memo} (stamps : m.Valid) :
    Live c [] ⟨c.arena, c.nodes, ix, m.start c.nodes.length⟩ := by
  refine ⟨⟨c.body, .refl _ _, .refl _, ok, stamps.start _, Memo.gen_pos m _,
    by simp only [Memo.start_length]; exact Nat.le_max_right _ _⟩, ?_, Nat.le_add_right _ _⟩
  intro i slot hit
  rw [stamps.unseen] at hit
  cases hit
  exact True.intro

theorem Live.compress {a : Arena} (live : Live c stack s) (eq : Equivalent s.arena a) :
    Live c stack { s with arena := a } := by
  have change := Change.lookup (s := s) live.body.ready eq
  exact ⟨⟨live.body.equivalent eq, live.growth.trans change.growth, live.same.trans eq,
    live.index, live.stamps, live.positive, live.covers⟩, fun hit => live.claims hit, live.budget⟩

theorem Safe.write (safe : Safe c s) (i : Nat) (slot : Slot) :
    Safe c { s with memo := s.memo.put i slot } :=
  ⟨safe.body, safe.growth, safe.same, safe.index, safe.stamps.put i slot, safe.positive,
    by simp [Memo.put, safe.covers]⟩

theorem Live.write {next : List Nat} {k : Nat} (live : Live c stack s k) (inside : i < c.nodes.length)
    (entry : Claim c s.nodes next i slot) (carry : ∀ j ∈ stack, i ≠ j → j ∈ next)
    (used : slot ≠ .fresh)
    (cost : next.length ≤ k + if s.memo.read i = some .fresh then 1 else 0) :
    Live c next { s with memo := s.memo.put i slot } := by
  have charge := Memo.charge live.stamps live.covers inside used
  have prior := live.budget
  refine ⟨live.toSafe.write i slot, ?_, ?budget⟩
  case budget =>
    change s.nodes.length + next.length ≤ c.nodes.length + (s.memo.put i slot).visits c.nodes.length
    omega
  intro j value hit
  rw [Memo.read_put live.stamps (Nat.lt_of_lt_of_le inside live.covers)] at hit
  split at hit
  · rename_i same
    cases hit
    subst j
    exact entry
  · rename_i diff
    have old := live.claims hit
    cases value with
    | active => exact ⟨carry j old.1 diff, old.2⟩
    | fresh | done _ | unresolved _ | malformed => exact old

theorem Live.enter (live : Live c stack s) (head : Concrete c.nodes r)
    (miss : s.memo.read r.index = some .fresh) :
    Live c (r.index :: stack) { s with memo := s.memo.put r.index .active } := by
  obtain ⟨row, hit, plain⟩ := head
  exact live.write (List.getElem?_eq_some_iff.mp hit).choose
    ⟨List.mem_cons_self .., row, hit, plain⟩ (fun _ h _ => List.mem_cons_of_mem _ h)
    (by decide) (by simp [miss])

theorem Live.leave (live : Live c (i :: stack) s stack.length) (inside : i < c.nodes.length)
    (entry : Claim c s.nodes stack i slot) (used : slot ≠ .fresh) :
    Live c stack { s with memo := s.memo.put i slot } :=
  live.write inside entry (fun _ mem diff => (List.mem_cons.mp mem).resolve_left (Ne.symm diff))
    used (Nat.le_add_right _ _)

theorem Live.reuse {ix : ι} (live : Live c stack s) (ok : c.provider.valid s.nodes ix) :
    Live c stack { s with index := ix } :=
  ⟨⟨live.body, live.growth, live.same, ok, live.stamps, live.positive, live.covers⟩,
    fun hit => live.claims hit, live.budget⟩

/-- A cache entry still refers to the same closed rows after appending
another sibling's result. The proof needs no cache revalidation pass. -/
theorem Live.extend {ix : ι} (live : Live c (i :: stack) s)
    (ok : c.provider.valid (s.nodes ++ [row]) ix) (plain : variableOf row = none)
    (safe : RefersTo s.nodes row) (space : s.nodes.length < 2^32) :
    let post := { s with nodes := s.nodes ++ [row], index := ix }
    Change s post ∧ Live c (i :: stack) post stack.length := by
  have grow := Fresh.ConcreteRow.growth live.body.ready plain
  refine ⟨⟨grow, .refl _, ⟨_, rfl⟩⟩,
    ⟨live.body.append plain safe space, live.growth.trans grow, live.same, ok,
      live.stamps, live.positive, live.covers⟩, ?_, ?budget⟩
  case budget =>
    simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.add_assoc, Nat.add_comm 1] using live.budget
  intro i value hit
  have old := live.claims hit
  cases value with
  | done y => exact Image.grow old grow
  | fresh | active | unresolved _ | malformed => exact old

end Blood.Compiler.Infer.Zonk
