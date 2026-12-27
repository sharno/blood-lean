import Blood.Compiler.Infer.Zonk.Visit

namespace Blood.Compiler.Infer.Zonk
open Fresh.Source (Unsupported Interner)
open Unify (norm norm_fixed Growth History)
open Fresh (Scoped RefersTo Aligned)

variable {ι : Type} {c : Context ι} {s p t : State ι}
  {x y z r : TypeId} {row other : Ty} {stack : List Nat} {i n : Nat} {o : Origin} {v : Var}
  {slot : Slot}
variable {xs ys zs : List Nat} {ns : List Ty} {go : Go ι}

/-- On publication the new child vector may equal the input vector
only if the physical ID was kept. -/
theorem Images.finish (live : Live c (r.index :: stack) s stack.length)
    (hit : c.nodes[r.index]? = some row) (plain : variableOf row = none)
    (found : s.nodes[y.index]? = some other)
    (label : row.layer.label id = other.layer.label id)
    (stable : row.children = other.children → y = r)
    (images : Images c row.children s.nodes other.children) :
    Closes c stack s r (done s r y) := by
  have fixed := norm_fixed (t := r) ⟨row, hit, plain⟩ c.arena
  have image : Image c.nodes c.arena s.nodes r y :=
    .node (by rw [fixed]; exact hit) plain found label images.size
      (fun same => (stable same).trans fixed.symm) images.each
  have closed := live.leave (slot := .done y) (List.getElem?_eq_some_iff.mp hit).choose image (by nofun)
  exact ⟨.ok y, _, rfl, .cache _ _, .ok closed image⟩

theorem Images.changed (live : Live c (r.index :: stack) s stack.length)
    (hit : c.nodes[r.index]? = some row) (plain : variableOf row = none)
    (found : s.nodes[y.index]? = some other)
    (built : row.withChildren ys = some other) (different : ys ≠ row.children)
    (images : Images c row.children s.nodes ys) :
    Closes c stack s r (done s r y) := by
  obtain ⟨_, label, kids⟩ := (Ty.withChildren_iff _ _ _).mp built
  exact Images.finish live hit plain found label.symm
    (fun same => False.elim (different (kids.symm.trans same.symm))) (kids.symm ▸ images)

/-- A successful traversal never invokes the interner on an unchanged
row. On a change, even a refusal has an exact result and post-state. -/
theorem Images.rebuild (live : Live c (r.index :: stack) s)
    (hit : c.nodes[r.index]? = some row) (plain : variableOf row = none)
    (images : Images c row.children s.nodes ys) :
    Closes c stack s r (Zonk.rebuild c.provider.emit s r row ys) := by
  rw [Zonk.rebuild]
  split
  next same =>
    subst ys
    exact images.finish live.release hit plain (y := r) (live.growth.keep hit) rfl (fun _ => rfl)
  next different =>
    obtain ⟨other, built⟩ := row.withChildren_total images.size.symm
    obtain ⟨_, label, kids⟩ := (Ty.withChildren_iff _ _ _).mp built
    have concrete := concrete_label plain label.symm
    have safe : RefersTo s.nodes other := by
      rw [Fresh.RefersTo, kids]
      exact images.in_range
    obtain ⟨out, after, ix, run, ok, pub⟩ :=
      c.provider.run live.index live.body.size concrete safe
    simp only [built, Option.bind_eq_bind, Option.bind_some, run]
    cases pub with
    | refused e =>
      have current := live.reuse ok
      exact ⟨_, _, rfl, ⟨.refl _ _, .refl _, List.prefix_refl _⟩,
        .refused current.toSafe ⟨by
          have lim := current.limit
          simp only [List.length_cons] at lim
          exact Nat.lt_of_succ_le (Nat.le_trans (Nat.add_le_add_left (Nat.succ_pos _) _) lim),
          _, _, live.index, concrete, safe, run⟩⟩
    | @hit y present =>
      have same : Change s { s with index := ix } := ⟨.refl _ _, .refl _, List.prefix_refl _⟩
      exact Returns.prior same (images.changed (live.reuse ok).release hit plain present built different)
    | added space =>
      obtain ⟨grow, next⟩ := live.extend ok concrete safe space
      exact Returns.prior grow ((images.grow grow.growth).changed next hit plain
        (y := ⟨s.nodes.length⟩) (by simp) built different)

end Blood.Compiler.Infer.Zonk
