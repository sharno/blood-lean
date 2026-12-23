import Blood.Compiler.Safety

/-! Identity conservation for the register semantics. The argument does not
inspect the certificate or assume unique identities. A successful move is a
withdrawal followed by a deposit with exactly the same payload. -/
namespace Blood.Compiler

variable {α : Type}

/-- Only an owner contributes a resource identity. -/
def Cell.ids : Cell α → List α
  | .owner id => [id]
  | .bits | .loan _ | .package .. | .hole => []

/-- The multiset of all live rights to dispose of a resource. -/
def inventory (s : Store α) : List α := s.flatMap fun row => row.2.ids

/-- An operation can carry a value into or out of a store. Include both
sides of that transfer while comparing resource multisets. -/
structure Balance (before after : Store α) (sent received : List α) : Prop where
  /-- The operation does not introduce new locations. -/
  layout : before.map Prod.fst = after.map Prod.fst
  /-- Every identity, including multiplicities, balances. -/
  resources : (sent ++ inventory before).Perm (received ++ inventory after)

/-- No ownership crosses the boundary of a complete instruction. -/
abbrev Conserves (before after : Store α) := Balance before after [] []

variable {s mid out : Store α} {p q : Place} {v old : Cell α}

@[simp] private theorem inventory_cons (p : Place) (v : Cell α) (s : Store α) :
    inventory ((p, v) :: s) = v.ids ++ inventory s := rfl

private theorem ids_free (h : v.free = true) : v.ids = [] := by
  cases v <;> simp_all [Cell.free, Cell.ids]

@[simp] private theorem ids_revoke (f : Place → Bool) (v : Cell α) :
    (v.revoke f).ids = v.ids := by
  cases v with
  | bits | hole | owner => rfl
  | «package» shape sources =>
    by_cases h : sources.any (Lender.affected f) <;> simp [Cell.revoke, Cell.ids, h]
  | loan l =>
    cases l with
    | held => rfl
    | storage p => by_cases h : f p <;> simp [h, Cell.revoke, Cell.ids]

private theorem revoke_keeps (f : Place → Bool) (s : Store α) : Conserves s (Store.revoke f s) := by
  refine ⟨by simp [Store.revoke, Function.comp_def], ?_⟩
  have h : inventory (Store.revoke f s) = inventory s := by
    induction s with
    | nil => rfl
    | cons entry rest ih =>
      obtain ⟨p, v⟩ := entry
      change inventory ((p, v.revoke f) :: Store.revoke f rest) = _
      simp only [inventory_cons, ids_revoke, ih]
  rw [h]

private theorem Balance.finish {incoming outgoing : List α}
    (first : Balance s mid incoming outgoing) (next : Conserves mid out) :
    Balance s out incoming outgoing :=
  ⟨first.layout.trans next.layout, first.resources.trans
    ((show (inventory mid).Perm (inventory out) from next.resources).append_left outgoing)⟩

private theorem exchange_balance (ok : Store.exchange p v s = some (old, out)) :
    Balance s out v.ids old.ids := by
  induction s generalizing out with
  | nil => contradiction
  | cons entry rest ih =>
    obtain ⟨q, w⟩ := entry
    rw [Store.exchange] at ok
    split at ok
    · simp only [Option.some.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      refine ⟨rfl, ?_⟩
      simpa only [inventory_cons, List.append_assoc] using
        (List.perm_append_comm (l₁ := v.ids) (l₂ := w.ids)).append_right (inventory rest)
    · obtain ⟨⟨found, tail⟩, exchanged, eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      have h := ih exchanged
      refine ⟨by simp [h.layout], ?_⟩
      classical
      apply List.perm_iff_count.mpr
      intro id
      have counts := h.resources.count_eq id
      simp only [inventory_cons, List.count_append] at counts ⊢
      omega

private theorem take_balance (ok : Store.take p s = some (v, out)) :
    Balance s out [] v.ids := by
  obtain ⟨⟨old, tail⟩, step, result⟩ := Option.bind_eq_some_iff.mp ok
  simp at result
  obtain ⟨_, rfl, rfl⟩ := result
  exact (exchange_balance step).finish (revoke_keeps _ _)

private theorem put_balance (ok : Store.put p v s = some out) :
    Balance s out v.ids [] := by
  obtain ⟨⟨old, tail⟩, step, result⟩ := Option.bind_eq_some_iff.mp ok
  simp at result
  obtain ⟨free, rfl⟩ := result
  have h := exchange_balance step
  rw [ids_free free] at h
  exact h.finish (revoke_keeps _ _)

private theorem move_keeps (ok : Store.move p q s = some out) : Conserves s out := by
  obtain ⟨⟨v, tail⟩, taken, put⟩ := Option.bind_eq_some_iff.mp ok
  have first := take_balance taken
  have last := put_balance put
  exact ⟨first.layout.trans last.layout, first.resources.trans last.resources⟩

private theorem put_free (free : v.free = true) (ok : Store.put p v s = some out) :
    Conserves s out := by
  have h := put_balance ok
  rw [ids_free free] at h
  exact h

private theorem read_keeps {site : Site} (ok : Store.read site p s = some out) :
    Conserves s out := by
  unfold Store.read at ok
  cases h : site.release with
  | take => rw [h] at ok; exact move_keeps ok
  | dropAfter => simp [h] at ok
  | read | copy =>
    simp only [h] at ok
    obtain ⟨value, _, result⟩ := Option.bind_eq_some_iff.mp ok
    cases value <;> simp only [beq_self_eq_true, ite_true] at result
    all_goals first | contradiction | exact put_free rfl result

private theorem scope_keeps {ids : List Nat} (ok : Store.scopeEnd ids s = some out) :
    Conserves s out := by
  induction s generalizing out with
  | nil =>
    simp [Store.scopeEnd] at ok
    subst out
    exact ⟨rfl, .refl _⟩
  | cons entry rest ih =>
    obtain ⟨p, v⟩ := entry
    obtain ⟨tail, ran, result⟩ := Option.bind_eq_some_iff.mp ok
    have h := ih ran
    have perm : (inventory rest).Perm (inventory tail) := h.resources
    split at result
    · simp at result
      obtain ⟨free, rfl⟩ := result
      refine ⟨by simp [h.layout], ?_⟩
      simp only [inventory_cons, ids_free free, List.nil_append]
      exact perm
    · cases result
      refine ⟨by simp [h.layout], ?_⟩
      simpa using perm.append_left v.ids

private theorem primitive_free {kind : Intrinsic} {args : List Arg}
    (ok : Store.primitive s kind args = some v) : v.free = true := by
  unfold Store.primitive at ok
  split at ok
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ok
    rfl
  · split at ok <;> cases ok <;> rfl
  · split at ok
    · split at ok <;> cases ok <;> rfl
    · contradiction
  all_goals contradiction

/-- One successful instruction preserves the slot layout and the multiset
of owners, even if the code was never submitted to a verifier. -/
theorem execute_conserves {op : Op} (ok : execute op s = some out) : Conserves s out := by
  unfold execute at ok
  split at ok
  case isFalse => contradiction
  cases op with
  | read => exact read_keeps ok
  | fill => exact move_keeps ok
  | make =>
    obtain ⟨_, _, put⟩ := Option.bind_eq_some_iff.mp ok
    exact put_free rfl put
  | scopeEnd => exact scope_keeps ok
  | pure =>
    rw [transfer] at ok
    split at ok
    · exact put_free rfl ok
    · contradiction
  | intrinsic =>
    obtain ⟨_, made, put⟩ := Option.bind_eq_some_iff.mp ok
    exact put_free (primitive_free made) put
  | call | bind | enter | leave => contradiction

/-- Conservation also holds at every intra-block prefix. -/
theorem sequence_conserves {ops : List Op} (ok : sequence ops s = some out) : Conserves s out := by
  induction ops generalizing s with
  | nil =>
    have h : s = out := Option.some.inj ok
    subst out
    exact ⟨rfl, .refl _⟩
  | cons op tail ih =>
    obtain ⟨_, step, rest⟩ := Option.bind_eq_some_iff.mp ok
    exact (execute_conserves step).finish (ih rest)

/-- The control transfer carries no implicit resource changes. -/
theorem runBlock_conserves {block : Block} (ok : runBlock block s = some out) :
    Conserves s out :=
  sequence_conserves (Option.filter_eq_some_iff.mp ok).1

/-- All visits to all labels preserve every starting identity. -/
theorem arrivals_conserve {b : Body} {i : Nat} (ran : Arrives b runBlock s i out) :
    Conserves s out := by
  induction ran with
  | entry => exact ⟨rfl, .refl _⟩
  | follow _ _ step _ ih => exact ih.finish (runBlock_conserves step)

/-- Exactly one register leaves the frame along a normal or failure edge. -/
def Sends (term : Term) (t : Nat) : Prop :=
  term = .ret t ∨ ∃ row, term = .raise row t

/-- Resources delivered to the caller in the retained arguments and the
one output register of this particular exit. -/
def deliveredIds (b : Body) (t : Nat) (s : Store α) : List α :=
  inventory (s.filter fun row => decide (row.1 ∈ temp t :: b.retained))

private theorem delivered_inventory {b : Body} {t : Nat} (ok : b.accounted t s = true) :
    deliveredIds b t s = inventory s := by
  unfold Body.accounted at ok
  induction s with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨p, v⟩ := entry
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have tail := ih ok.2
    unfold deliveredIds at tail ⊢
    by_cases h : p ∈ temp t :: b.retained
    · simp only [List.filter_cons, decide_eq_true h, ↓reduceIte, inventory_cons, tail]
    · have free : v.free = true := by simpa only [decide_eq_false h, Bool.false_or] using ok.1
      simp only [List.filter_cons, decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
        tail, inventory_cons, ids_free free, List.nil_append]

theorem Verified.accounted {b : Body} (v : Verified b) {labels : Place → α} {i t : Nat}
    {block : Block} (ran : Arrives b runBlock (b.start labels) i s)
    (found : b.blocks[i]? = some block) (step : runBlock block s = some out)
    (sent : Sends block.term t) : b.accounted t out = true := by
  have checked := (v.checked_post ran found step).2
  rcases sent with eq | ⟨_, eq⟩ <;> simpa [eq, Body.closeAt] using checked

/-- Every occurrence of a starting identity is delivered at either kind
of exit. No identity can be left in the callee frame or duplicated. -/
theorem Verified.linear {b : Body} (v : Verified b) {labels : Place → α} {i t : Nat}
    {block : Block} (ran : Arrives b runBlock (b.start labels) i s)
    (found : b.blocks[i]? = some block) (step : runBlock block s = some out)
    (sent : Sends block.term t) :
    (deliveredIds b t out).Perm (inventory (b.start labels)) := by
  rw [delivered_inventory (v.accounted ran found step sent)]
  exact ((arrivals_conserve ran).finish (runBlock_conserves step)).resources.symm

/-- With distinct inputs, each original token occurs exactly once in the
outgoing storage. All other identities have multiplicity zero. -/
theorem Verified.exactly_once [DecidableEq α] {b : Body} (v : Verified b)
    {labels : Place → α} {i t : Nat} {block : Block}
    (distinct : (inventory (b.start labels)).Nodup)
    (ran : Arrives b runBlock (b.start labels) i s)
    (found : b.blocks[i]? = some block) (step : runBlock block s = some out)
    (sent : Sends block.term t) (id : α) :
    (deliveredIds b t out).count id = if id ∈ inventory (b.start labels) then 1 else 0 :=
  ((v.linear ran found step sent).count_eq id).trans distinct.count

/-- Only record and text inputs start with an ownership right. -/
def Body.owners (b : Body) : List Place :=
  b.parameters.filter fun p => (b.typeOf p).any Ty.resource

/-- Identify the initial resource set from the declarations and slot layout. -/
theorem start_inventory (b : Body) (labels : Place → α) :
    inventory (b.start labels) = b.owners.map labels := by
  have empty (ps : List Nat) (f : Nat → Place) :
      inventory (ps.map fun i => (f i, (Cell.hole : Cell α))) = [] := by
    simp [inventory, List.flatMap_map, Cell.ids]
  unfold Body.start
  have append (x y : Store α) : inventory (x ++ y) = inventory x ++ inventory y :=
    List.flatMap_append
  simp only [append, empty, List.append_nil, Body.owners]
  generalize b.parameters = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, inventory_cons, ih, List.filter_cons, Body.initialCell]
    cases b.typeOf p with
    | none => rfl
    | some ty => cases ty <;> rfl

/-- Disjoint parameter slots give distinct resource names whenever the
labelling function is injective. In particular one can use the places themselves. -/
theorem Verified.distinct {b : Body} (v : Verified b) {labels : Place → α}
    (inj : Function.Injective labels) : (inventory (b.start labels)).Nodup := by
  rw [start_inventory]
  have apart := of_decide_eq_true (Bool.and_eq_true_iff.mp v.layout).1
  apply List.pairwise_map.mpr
  apply (apart.filter (fun p => (b.typeOf p).any Ty.resource)).imp
  intro a c sep eq
  have same := inj eq
  subst c
  simp [Separate] at sep

/-- An exact-once result with the identity of each input given by its place. -/
theorem Verified.once_per_place {b : Body} (v : Verified b)
    {i t : Nat} {block : Block} {before after : Store Place}
    (ran : Arrives b runBlock (b.start id) i before)
    (found : b.blocks[i]? = some block) (step : runBlock block before = some after)
    (sent : Sends block.term t) (p : Place) :
    (deliveredIds b t after).count p = if p ∈ b.owners then 1 else 0 := by
  simpa [start_inventory] using v.exactly_once (v.distinct Function.injective_id) ran found step sent p

end Blood.Compiler
