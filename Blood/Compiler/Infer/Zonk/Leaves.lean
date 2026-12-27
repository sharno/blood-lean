import Blood.Compiler.Infer.Zonk.Rebuild

namespace Blood.Compiler.Infer.Zonk
open Fresh.Source (Unsupported Interner)
open Unify (norm norm_fixed Growth History)
open Fresh (Scoped RefersTo Aligned)

variable {ι : Type} {c : Context ι} {s p t : State ι}
  {x y z r : TypeId} {row other : Ty} {stack : List Nat} {i n : Nat} {o : Origin} {v : Var}
  {slot : Slot}
variable {xs ys zs : List Nat} {ns : List Ty} {go : Go ι}

variable {a : Arena}

/-- Diagnostic provenance belongs to the representative's original
row, even if another variable supplied the current root constraint. -/
theorem original (bad : Blocked c.nodes c.arena x v) (same : Equivalent c.arena a) :
    ∃ origin, c.arena.origins[v.index]? = some origin ∧
      unresolved a v = .unresolved v origin ∧ unbound a v = (.unresolved v origin, a) := by
  obtain ⟨o, k, slot⟩ := bad.free
  have root : Root a.table.rows.slots v := ⟨.unbound o k, (same.terminal rfl).mpr slot, rfl⟩
  have inside : v.index < c.arena.origins.length := by
    rw [c.body.aligned.origins, ← same.count]
    exact root.valid
  have found := List.getElem?_eq_getElem inside
  have ok := Nat.not_le.mpr root.valid
  have err : unresolved a v = .unresolved v c.arena.origins[v.index] := by
    simp only [unresolved, ok, ↓reduceIte, same.origins, found]
  exact ⟨_, found, err, by simp only [unbound, ok, ↓reduceIte, Arena.lookup_root root, err]⟩

theorem blocked_root (head : Resolves c.nodes c.arena r r)
    (hit : c.nodes[r.index]? = some (.infer v.index)) : Blocked c.nodes c.arena r v := by
  obtain ⟨_, _, _, _, free⟩ := head.infer hit
  exact .root (by rw [norm, head.normal]; exact hit) free

theorem image_leaf (growth : Growth c.nodes s.nodes c.arena s.arena)
    (hit : c.nodes[r.index]? = some row) (plain : variableOf row = none)
    (leaf : row.children = []) : Image c.nodes c.arena s.nodes r r := by
  have fixed := norm_fixed (t := r) ⟨row, hit, plain⟩ c.arena
  exact .node (by rw [fixed]; exact hit) plain (growth.keep hit) rfl rfl
    (fun _ => fixed.symm) (by simp [Unify.children, leaf])

theorem Live.unbound (live : Live c stack s) (head : Resolves c.nodes c.arena r r)
    (hit : c.nodes[r.index]? = some (.infer v.index)) :
    Closes c stack s r (miss c.provider.emit go s r (.infer v.index)) := by
  have bad := blocked_root (c := c) head hit
  obtain ⟨o, origin, _, run⟩ := original bad live.same
  have mark := live.write (slot := .unresolved v) (next := stack) head.output bad
    (fun _ h _ => h) (by nofun) (Nat.le_add_right _ _)
  rw [miss, show variableOf (.infer v.index) = some v from rfl]
  simp only [run]
  exact ⟨_, _, rfl, .cache _ _, .unresolved mark bad origin⟩

theorem Live.leaf (live : Live c stack s) (hit : c.nodes[r.index]? = some row)
    (plain : variableOf row = none) (leaf : row.children = []) :
    Closes c stack s r (done s r r) := by
  have image := image_leaf (c := c) (s := s) live.growth hit plain leaf
  have mark := live.write (slot := .done r) (next := stack)
    (List.getElem?_eq_some_iff.mp hit).choose image (fun _ h _ => h) (by nofun) (Nat.le_add_right _ _)
  exact ⟨_, _, rfl, .cache _ _, .ok mark image⟩

end Blood.Compiler.Infer.Zonk
