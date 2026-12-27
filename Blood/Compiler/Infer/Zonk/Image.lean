import Blood.Compiler.Infer.Zonk.Pairs

namespace Blood.Compiler.Infer.Zonk
open Unify (norm norm_fixed Fits Growth Pair Signatures children)

variable {nodes before after : List Ty} {a b : Arena} {x y z r : TypeId}
  {row other : Ty} {v : Var} {o : Origin} {n i j : Nat}
variable {xs ys : List Nat} {p : Pair}
open Types (Label Layer)

private def relabel {δ : Type} (f : Types.Path → δ) : Label Types.Path → Label δ
  | .atom value => .atom value
  | .single k => .single k
  | .view => .view
  | .group k => .group k
  | .nominal k path => .nominal k (f path)
  | .infer v => .infer v

private theorem relabel_eq {δ : Type} (f : Types.Path → δ) (layer : Layer) :
    relabel f (layer.label id) = layer.label f := by cases layer <;> rfl

theorem label_eq {δ : Type} (f : Types.Path → δ) (same : row.layer.label id = other.layer.label id) :
    row.layer.label f = other.layer.label f := by
  rw [← relabel_eq, same, relabel_eq]

private theorem inference_label {v : Var} (t : Ty) :
    t.layer.label id = .infer v.index ↔ variableOf t = some v := by
  cases t <;> cases v <;> simp [Ty.layer, Layer.label, variableOf]

theorem concrete_label (plain : variableOf row = none)
    (same : row.layer.label id = other.layer.label id) : variableOf other = none := by
  cases eq : variableOf other with
  | none => rfl
  | some v =>
    have also := (inference_label row).mp (same.trans ((inference_label other).mpr eq))
    rw [plain] at also
    contradiction

theorem Closed.concrete (closed : Closed nodes x) : Concrete nodes x := by
  cases closed with
  | node hit head => exact ⟨_, hit, head⟩

theorem Image.closed (image : Image before a after x y) : Closed after y := by
  induction image with
  | node _ head output label size _ _ ih =>
    refine .node output (concrete_label head label) ?_
    intro j mem
    obtain ⟨p, hit, rfl⟩ := paired_right size mem
    exact ih p hit

theorem Image.solved (image : Image before a after x y) : Solved before a x := by
  induction image with
  | node input head _ _ size _ _ ih =>
    refine .node input head ?_
    intro i mem
    obtain ⟨p, hit, rfl⟩ := paired_left size mem
    exact ih p hit

/-- Closed inputs keep their exact ID even when a duplicate row
with a smaller physical ordinal exists. -/
theorem Image.stable (image : Image before a after x y) (closed : Closed before x) : y = x := by
  induction image with
  | @node x y l r input head _ _ size same _ ih =>
    have fixed := norm_fixed closed.concrete a
    rw [fixed] at input
    cases closed with
    | node hit _ all =>
      rw [input] at hit
      cases hit
      apply Eq.trans _ fixed
      exact same (paired_eq size fun p mem => (ih p mem (all _ (left_mem size mem))).symm)

/-- The original and closed type still satisfy the exact mode of
the unifier for any interpretation of nominal paths. -/
theorem Image.fits (image : Image before a after x y)
    (growth : Growth before after a b) (sigs : Signatures) :
    Fits after sigs b .exact x y := by
  induction image with
  | @node x y l r input head output label size _ _ ih =>
    have plain := concrete_label head label
    unfold Fits
    rw [growth.heads x, norm_fixed ⟨_, output, plain⟩ b]
    refine .shape (growth.keep input) output head plain (label_eq _ label) size ?_
    intro p mem
    have rel : Unify.childRel .exact l = .exact := by simp [Unify.childRel]
    rw [rel]
    exact ih p mem

theorem Image.grow {more : List Ty} {c : Arena} (image : Image before a after x y)
    (growth : Growth after more b c) : Image before a more x y := by
  induction image with
  | node input head output label size stable _ ih =>
    exact .node input head (growth.keep output) label size stable ih

theorem Image.at_head (image : Image before a after x y)
    (same : norm before a z = norm before a x) : Image before a after z y := by
  cases image with
  | node input head output label size stable all =>
    rw [← same] at input stable
    exact .node input head output label size stable all

end Blood.Compiler.Infer.Zonk
