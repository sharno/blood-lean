import Blood.Compiler.Infer.Unify.Invariant

/-! Equations in a final inference arena. A witness describes the types
as they now stand. It has no solver fuel, memo table or journal, and
does not prescribe which order was used to solve the children. -/
namespace Blood.Compiler.Infer.Unify
open Types (Rel)
open Types.Floyd (point point_step stationary)
open Types.Views (link link_iff)

/-- Agreement of two resolved heads. `never` on the supplied side works
in either directional mode. Only reads can remove a view. -/
inductive Agrees (nodes : List Ty) (sigs : Signatures) (a : Arena) :
    Rel → TypeId → TypeId → Prop where
  /-- Includes the identical-ID shortcut before a table lookup. -/
  | same {rel x} : Agrees nodes sigs a rel x x
  /-- An unreachable expression can supply either a read or a write. -/
  | supplied {rel x y} (directed : rel ≠ .exact) (hit : nodes[y.index]? = some .never) :
      Agrees nodes sigs a rel x y
  /-- The read comparison is also permissive on the expected side. -/
  | expected {x y} (hit : nodes[x.index]? = some .never) : Agrees nodes sigs a .read x y
  /-- A leading read view on the expected type. -/
  | left {x y u : TypeId} (hit : nodes[x.index]? = some (.view u.index))
      (inner : Agrees nodes sigs a .read (norm nodes a u) y) : Agrees nodes sigs a .read x y
  /-- A leading read view on the supplied type. -/
  | right {x y u : TypeId} (hit : nodes[y.index]? = some (.view u.index))
      (inner : Agrees nodes sigs a .read x (norm nodes a u)) : Agrees nodes sigs a .read x y
  /-- The constructor, dimensions, nominal identity, binders and arity
  agree. Each corresponding child pair must also agree in this arena. -/
  | shape {rel} {x y : TypeId} {l r : Ty}
      (lhs : nodes[x.index]? = some l) (rhs : nodes[y.index]? = some r)
      (lc : variableOf l = none) (rc : variableOf r = none)
      (label : l.layer.label (name sigs) = r.layer.label (name sigs))
      (size : l.children.length = r.children.length)
      (all : ∀ p ∈ children l r, Agrees nodes sigs a (childRel rel l)
        (norm nodes a p.left) (norm nodes a p.right)) : Agrees nodes sigs a rel x y

/-- The original equation holds after all substitutions. -/
def Fits (nodes : List Ty) (sigs : Signatures) (a : Arena) (rel : Rel) (x y : TypeId) : Prop :=
  Agrees nodes sigs a rel (norm nodes a x) (norm nodes a y)

/-- The private completed-pair set is a collection of exact facts. -/
def Certified (nodes : List Ty) (sigs : Signatures) (a : Arena) (m : Memo) : Prop :=
  ∀ p ∈ m.solved, Fits nodes sigs a .exact p.left p.right

variable {nodes : List Ty} {sigs : Signatures} {a b : Arena} {rel : Rel}
  {x y u : TypeId} {m : Memo} {p : Pair}

theorem Fits.of_eq (eq : norm nodes a x = norm nodes a y) : Fits nodes sigs a rel x y := by
  unfold Fits
  rw [eq]
  exact .same

theorem Fits.supplied (directed : rel ≠ .exact) (hit : nodes[y.index]? = some .never) :
    Fits nodes sigs a rel x y := by
  unfold Fits
  rw [norm_fixed ⟨_, hit, rfl⟩]
  exact .supplied directed hit

theorem Fits.expected (hit : nodes[x.index]? = some .never) : Fits nodes sigs a .read x y := by
  unfold Fits
  rw [norm_fixed ⟨_, hit, rfl⟩]
  exact .expected hit

/-- An exact comparison of the borrowed element is sufficient for
read compatibility. A matched view may itself contain more views. -/
theorem Agrees.read_exact (ok : Agrees nodes sigs a rel x y) (eq : rel = .exact) :
    Agrees nodes sigs a .read x y := by
  induction ok with
  | same => exact .same
  | supplied directed => exact False.elim (directed eq)
  | expected | left | right => contradiction
  | @shape r u v l t lhs rhs lc rc label size all ih =>
    subst r
    refine .shape lhs rhs lc rc label size ?_
    intro p mem
    cases hv : (view l).isSome with
    | false => simpa [childRel, hv] using all p mem
    | true => simpa [childRel, hv] using ih p mem (by simp [childRel])

theorem Fits.left (hit : nodes[x.index]? = some (.view u.index))
    (inner : Fits nodes sigs a .read u y) : Fits nodes sigs a .read x y := by
  unfold Fits
  rw [norm_fixed ⟨_, hit, rfl⟩]
  exact .left hit inner

theorem Fits.right (hit : nodes[y.index]? = some (.view u.index))
    (inner : Fits nodes sigs a .read x u) : Fits nodes sigs a .read x y := by
  unfold Fits
  rw [norm_fixed ⟨_, hit, rfl⟩]
  exact .right hit inner

theorem Agrees.later (ok : Agrees nodes sigs a rel x y) (ab : Extends a b)
    (start : Ready nodes a) (finish : Ready nodes b) : Fits nodes sigs b rel x y := by
  induction ok with
  | same => exact .of_eq rfl
  | supplied directed hit => exact .supplied directed hit
  | expected hit => exact .expected hit
  | left hit _ ih =>
    apply Fits.left hit
    simpa only [Fits, ab.renormalize start finish] using ih
  | right hit _ ih =>
    apply Fits.right hit
    simpa only [Fits, ab.renormalize start finish] using ih
  | shape lhs rhs lc rc label size _ ih =>
    unfold Fits
    rw [norm_fixed ⟨_, lhs, lc⟩, norm_fixed ⟨_, rhs, rc⟩]
    refine .shape lhs rhs lc rc label size ?_
    intro p hp
    simpa only [Fits, ab.renormalize start finish] using ih p hp

/-- An equation solved by an early sibling is still solved in the
state left by the last sibling, even if its free variables have changed. -/
theorem Fits.later (ok : Fits nodes sigs a rel x y) (ab : Extends a b)
    (start : Ready nodes a) (finish : Ready nodes b) : Fits nodes sigs b rel x y := by
  simpa only [Fits, ab.renormalize start finish] using Agrees.later ok ab start finish

theorem Certified.later (ok : Certified nodes sigs a m) (ab : Extends a b)
    (start : Ready nodes a) (finish : Ready nodes b) : Certified nodes sigs b m :=
  fun q h => (ok q h).later ab start finish

theorem Certified.fresh (nodes : List Ty) (sigs : Signatures) (a : Arena) :
    Certified nodes sigs a .fresh := by
  simp [Certified, Memo.fresh]

theorem Certified.insert (ok : Certified nodes sigs a m)
    (solved : Fits nodes sigs a .exact p.left p.right) : Certified nodes sigs a (m.remember p) := by
  intro q member
  rcases List.mem_insert_iff.mp member with rfl | old
  · exact solved
  · exact ok _ old

private theorem views (n : Nat)
    (eq : norm nodes a x = norm nodes a ⟨point (link nodes) y.index n⟩) :
    Fits nodes sigs a .read x y ∧ Fits nodes sigs a .read y x := by
  induction n generalizing y with
  | zero => exact ⟨.of_eq eq, .of_eq eq.symm⟩
  | succ n ih =>
    cases see : link nodes y.index with
    | none =>
      rw [stationary (i := 0) (x := y.index) see (Nat.zero_le _)] at eq
      exact ⟨.of_eq eq, .of_eq eq.symm⟩
    | some i =>
      rw [point_step see] at eq
      obtain ⟨forward, back⟩ := ih (y := ⟨i⟩) eq
      exact ⟨.right (link_iff.mp see) forward, .left (link_iff.mp see) back⟩

/-- Binding one variable to the view-stripped target solves the original
equation in either orientation. Only read mode can strip a view. -/
theorem strip_fits (eq : norm nodes a x = norm nodes a (strip nodes y rel)) :
    Fits nodes sigs a rel x y ∧ Fits nodes sigs a rel y x := by
  cases rel with
  | exact | write => exact ⟨.of_eq eq, .of_eq eq.symm⟩
  | read => exact views nodes.length eq

end Blood.Compiler.Infer.Unify
