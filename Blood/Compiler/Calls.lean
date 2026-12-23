import Blood.Compiler.Substitution

/-! Certificates for chains of direct calls with a forwarding wrapper in
each non-leaf frame. Execution follows the raw slot table and decodes the
actual acquisitions. The checker additionally requires exact graph equality,
compatible conventions, composed effects and origin evidence at every step. -/
namespace Blood.Compiler.Calls

/-- Resolve a call in one program, rejecting missing and ambiguous rows. -/
def target (program : List Decl) (caller : Decl) (f : Forward) : Option Decl := do
  let row ← caller.slots[f.target]?
  let [dest] := program.filter (·.row == row) | none
  return dest

/-- The finite alternatives that each function can actually return. -/
inductive Checked (program : List Decl) : Decl → List Borrow → Prop where
  /-- Ordinary graph verification covers the leaf, including loops. -/
  | leaf {d} (terminal : d.forward = none) (v : Verified d.body) :
      Checked program d v.candidates
  /-- The caller is a checked acquisition list and a single tail call. -/
  | call {d child f inner outer} :
      d.forward = some f → target program d f = some child →
      f.links d child = true → f.effects d.body child.body = true →
      Checked program child inner → inner.mapM f.liftLoan = some outer →
      outer.all (fun loan => d.body.listedAt loan.output loan.lender) = true →
      Checked program d outer

/-- Check a proposed call chain. The number of definitions is a sufficient
search budget for the supported acyclic wrappers. Leaf graph saturation has
its own work limit. Success always carries a checkable derivation. -/
def certify (program : List Decl) (work : Nat) :
    Nat → (d : Decl) → Option {loans : List Borrow // Checked program d loans}
  | 0, _ => none
  | depth + 1, d => do
    match h : d.forward with
    | none =>
      let v ← verify d.body work
      return ⟨v.candidates, .leaf h v⟩
    | some f =>
      match ht : target program d f with
      | none => none
      | some child =>
        if link : f.links d child then
          if changes : f.effects d.body child.body then
            let sub ← certify program work depth child
            match loans : sub.val.mapM f.liftLoan with
            | none => none
            | some ls =>
              if reported : ls.all (fun l => d.body.listedAt l.output l.lender) then
                return ⟨ls, .call h ht link changes sub.property loans reported⟩
              else none
          else none
        else none

/-- A chain of actual call entries. No certificate appears in these rules.
A wrapper has no local work after the call. -/
inductive Entered (program : List Decl) (root : Decl) (outer : Arguments) :
    Decl → Arguments → Prop where
  /-- The initial declaration. -/
  | here : Entered program root outer root outer
  /-- Enter the declaration named by the decoded call. -/
  | more {caller child f current inner} :
      Entered program root outer caller current → caller.forward = some f →
      target program caller f = some child → f.Binds current inner →
      Entered program root outer child inner

/-- A loan rebased across a stack must preserve both its position in the
result and the actual lender for every incoming handle and dynamic index. -/
def SameLoan (outer inner : Arguments) (dst src : Borrow) : Prop :=
  dst.output = src.output ∧ ∀ held values,
    dst.lender.location outer held values = src.lender.location inner held values

variable {program : List Decl} {root d : Decl} {loans : List Borrow}
  {outer inner : Arguments}

theorem Checked.reports (ok : Checked program d loans) {loan : Borrow}
    (hit : loan ∈ loans) : ReportsAt d.body loan.output loan.lender := by
  cases ok with
  | leaf _ v => exact v.reports_candidate hit
  | call _ _ _ _ _ _ reported => exact reports_of_check (List.all_eq_true.mp reported loan hit)

theorem Checked.direct (ok : Checked program d loans) : d.body.checkEffects = true := by
  cases ok with
  | leaf _ v =>
    have h := v.typed
    simp only [Body.typed, Bool.and_eq_true] at h
    exact h.1.1.1.1.2
  | call _ _ links => exact (linked_block links).2.2.2.2

/-- Every occupied frame either points at a resolvable call with legal
bindings or is itself a certified leaf. -/
theorem Checked.progress (ok : Checked program d loans) (actual : Arguments) :
    (d.forward = none ∧ ∃ v : Verified d.body, loans = v.candidates) ∨
    (∃ f child next, d.forward = some f ∧ target program d f = some child ∧
      f.links d child = true ∧ f.Binds actual next) := by
  cases ok with
  | leaf eq v => exact .inl ⟨eq, v, rfl⟩
  | @call _ child f _ _ eq dest link =>
    obtain ⟨next, binds⟩ := f.binds actual
    exact .inr ⟨f, child, next, eq, dest, link, binds⟩

private theorem mapped {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (map : xs.mapM f = some ys) {x : α} (hit : x ∈ xs) : ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a rest ih =>
    rw [List.mapM_cons] at map
    obtain ⟨b, head, tailOk⟩ := Option.bind_eq_some_iff.mp map
    obtain ⟨tail, restOk, eq⟩ := Option.bind_eq_some_iff.mp tailOk
    have equality : b :: tail = ys := Option.some.inj eq
    subst ys
    rcases List.mem_cons.mp hit with rfl | later
    · exact ⟨b, by simp, head⟩
    · obtain ⟨y, mem, atY⟩ := ih restOk later
      exact ⟨y, by simp [mem], atY⟩

/-- All transitive effects fit the outer claims. Every candidate can be
returned through all the wrappers without changing its meaning. -/
theorem Entered.preservation (entered : Entered program root outer d inner)
    (ok : Checked program root loans) :
    ∃ pending, Checked program d pending ∧
      (∀ mode, Covers (root.body.claims outer mode) (d.body.claims inner mode)) ∧
      (∀ src ∈ pending, ∃ dst ∈ loans, SameLoan outer inner dst src) := by
  induction entered with
  | here =>
    exact ⟨loans, ok, fun _ x hit => ⟨x, hit, List.prefix_refl _⟩,
      fun src hit => ⟨src, hit, rfl, fun _ _ => rfl⟩⟩
  | @more caller child f current inner _ decoded dest binds ih =>
    obtain ⟨pending, sub, covers, loansOk⟩ := ih
    cases sub with
    | leaf terminal => rw [terminal] at decoded; contradiction
    | @call _ child' f' next _ parsed target' _ effects checked map _ =>
      have eq := Option.some.inj (parsed.symm.trans decoded)
      subst f'
      have same := Option.some.inj (target'.symm.trans dest)
      subst child'
      refine ⟨next, checked, ?_, ?_⟩
      · intro mode path hit
        obtain ⟨mid, seen, localBound⟩ := Forward.covers effects binds mode path hit
        obtain ⟨top, listed, topBound⟩ := covers mode mid seen
        exact ⟨top, listed, topBound.trans localBound⟩
      · intro src hit
        obtain ⟨mid, member, moved⟩ := mapped map hit
        obtain ⟨dst, seen, place, sameAt⟩ := loansOk mid member
        exact ⟨dst, seen, place.trans (Forward.same_lender binds moved id id).1,
          fun held values => (sameAt held values).trans
            (Forward.same_lender binds moved held values).2⟩

/-- A direct access in any entered function is bounded at the root. -/
theorem Entered.effect (entered : Entered program root outer d inner)
    (ok : Checked program root loans) {t : Touch} {values : Indices} {path : Path}
    (seen : t ∈ d.body.touches)
    (hit : t.resolve inner d.body.binders.length values = some path) :
    ∃ top ∈ root.body.claims outer t.mode, top <+: path := by
  obtain ⟨_, sub, covers, _⟩ := entered.preservation ok
  obtain ⟨mid, mem, under⟩ := effect_covered sub.direct seen hit
  obtain ⟨top, listed, parent⟩ := covers t.mode _ mem
  exact ⟨top, listed, parent.trans under⟩

/-- Even a sequence interleaving writes from multiple dynamic frames must
respect the caller's checked change set. -/
theorem view_preserved (ok : Checked program root loans)
    {trace : List Path} {before after : Value} {view : Path}
    (safe : avoids view (root.body.claims outer .change) = true)
    (events : ∀ path ∈ trace, ∃ d inner, Entered program root outer d inner ∧
      ∃ t ∈ d.body.touches, t.mode = .change ∧
        ∃ values, t.resolve inner d.body.binders.length values = some path)
    (writes : ApplyWrites before trace after) : after.read view = before.read view := by
  have bound : Covers (root.body.claims outer .change) trace := by
    intro path hit
    obtain ⟨_, _, entered, t, seen, mode, _, got⟩ := events path hit
    rw [← mode]
    exact entered.effect ok seen got
  exact bound.preserves safe writes

end Blood.Compiler.Calls
