import Blood.Compiler.Infer.Unify.Extension
import Blood.Compiler.Infer.Unify.Journal

namespace Blood.Compiler.Infer.Unify
open Occurs (State)

/-- A free representative can become either a link or a binding.
Neither case can introduce a new free representative. -/
def unassigned : Slot → Bool
  | .unbound .. => true
  | .link _ | .bound _ => false

/-- A merge needs at most two saved rows, and a binding only one.
Reserve that much per free root, regardless of the number of child calls. -/
def trailBound (a : Arena) : Nat :=
  a.table.undo.length + 2 * a.table.rows.slots.countP unassigned

variable {nodes : List Ty} {s : State} {a : Arena} {v w : Var} {k h : Constraint}
  {t : TypeId} {out : Response}

theorem trailBound_le (a : Arena) :
    trailBound a ≤ a.table.undo.length + 2 * a.table.rows.slots.length :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ List.countP_le_length) _

theorem trailBound_free (free : Free a v v k) : a.table.undo.length + 2 ≤ trailBound a := by
  obtain ⟨_, _, _, slot⟩ := free
  obtain ⟨inside, hit⟩ := List.getElem?_eq_some_iff.mp slot
  have one := List.boole_getElem_le_countP (p := unassigned) inside
  simp only [hit, unassigned, ↓reduceIte] at one
  unfold trailBound
  omega

private theorem replace_free {xs : List Slot} {i : Nat} {prior : Slot}
    (atSlot : xs[i]? = some prior) (wasFree : unassigned prior = true) (next : Slot) :
    (xs.set i next).countP unassigned + 1 =
      xs.countP unassigned + (if unassigned next then 1 else 0) := by
  obtain ⟨inside, hit⟩ := List.getElem?_eq_some_iff.mp atSlot
  have one := List.boole_getElem_le_countP (p := unassigned) inside
  rw [List.countP_set inside, hit, wasFree, ite_eq_left rfl]
  rw [hit, wasFree, ite_eq_left rfl] at one
  omega

/-- Both writes of a successful union are covered by the disappearing
child. A rank increment and a constraint change share the winner's record. -/
theorem attach_bound {p : Pairing} {next : Option Slot} (joined : p.Joined a next) :
    trailBound (p.attach a next) ≤ trailBound a := by
  obtain ⟨_, _, _, _, _, high, low, _, winner⟩ := joined.kinds
  have parent := (Rows.read_iff.mp joined.parent).1
  have child := (Rows.read_iff.mp joined.child).1
  have first := replace_free parent (by rw [high]; rfl) (p.winner next).slot
  have live : unassigned (p.winner next).slot = true := by rw [winner]; rfl
  rw [live, ite_eq_left rfl] at first
  have kept : (a.table.rows.slots.set p.parent.index (p.winner next).slot)[p.child.index]? =
      some p.low.slot := by rw [List.getElem?_set_ne (Var.index_ne joined.apart), child]
  have second := replace_free kept (by rw [low]; rfl) (.link p.parent)
  rw [unassigned, ite_eq_right (by decide)] at second
  have budget := (Arena.attach_edits joined.toLoaded next).budget
  unfold trailBound
  rw [Pairing.rows joined.toLoaded]
  simp only [Rows.set]
  omega

theorem install_bound (ranked : Ranked a) (free : Free a v v k) (t : TypeId) :
    trailBound (a.install v t) ≤ trailBound a := by
  obtain ⟨_, _, _, slot⟩ := free
  obtain ⟨_, hit⟩ := ranked.read slot
  have less := replace_free slot rfl (.bound t)
  rw [unassigned, ite_eq_right (by decide)] at less
  have bound := (a.install_edits v t).budget
  have rows : (a.install v t).table.rows.slots = a.table.rows.slots.set v.index (.bound t) := by
    rw [Arena.install_eq hit]
  unfold trailBound
  rw [rows]
  omega

private theorem combine_bound {p : Pairing} {op oc : Origin} (loaded : p.Loaded a)
    (parent : p.high.slot = .unbound op k) (child : p.low.slot = .unbound oc h) (v w : Var) :
    trailBound (a.combine v w p).2 ≤ trailBound a := by
  unfold Arena.combine
  cases plan : p.plan with
  | error => exact Nat.le_refl _
  | ok next => exact attach_bound (Pairing.join loaded parent child plan)

/-- Joining a class with itself and rejecting incompatible literals
preserve the whole bound. No strict decrease is needed on those paths. -/
theorem union_bound (ranked : Ranked a) (left : Free a v v k) (right : Free a w w h) :
    trailBound (a.unionVars v w).2 ≤ trailBound a := by
  obtain ⟨_, _, lhs, x⟩ := left
  obtain ⟨_, _, rhs, y⟩ := right
  simp only [Arena.unionVars, Arena.lookup_root lhs.root, Arena.lookup_root rhs.root]
  by_cases eq : v = w
  · rw [Arena.unionRoots, ite_eq_left eq]
    exact Nat.le_refl _
  obtain ⟨_, lx⟩ := ranked.read x
  obtain ⟨_, ry⟩ := ranked.read y
  have loaded := Pairing.loaded eq lx ry
  rw [Arena.unionRoots, ite_eq_right eq, lx, ry]
  simp only
  unfold Pairing.order at loaded ⊢
  split at loaded
  · next loses => rw [ite_eq_left loses]; exact combine_bound loaded rfl rfl v w
  · next wins => rw [ite_eq_right wins]; exact combine_bound loaded rfl rfl v w

/-- Inside a transaction, a variable lookup, resolution and occurs
search cannot change the arena. Only the last union or install can log. -/
theorem bind_bound (valid : Ready nodes s.arena) (ranked : Ranked s.arena)
    (marked : s.arena.table.marks ≠ []) (free : Free s.arena v v k)
    (ran : s.bindVar nodes v t = some out) : trailBound out.2.arena ≤ trailBound s.arena := by
  have root : Root s.arena.table.rows.slots v := by
    obtain ⟨_, _, path, _⟩ := free
    exact path.root
  simp only [State.bindVar, Arena.lookup_root root,
    (s.arena.resolve_preserves nodes t).marked marked, State.bindHead] at ran
  split at ran
  · cases ran
    exact Nat.le_refl _
  · next row hit =>
    split at ran
    · next w found =>
      cases ran
      rw [variableOf_iff.mp found] at hit
      by_cases inside : t.index < nodes.length
      · obtain ⟨_, other⟩ := (valid.idempotent inside).1.infer hit
        exact union_bound ranked free other
      · have outside := Nat.le_of_not_gt inside
        simp [Arena.resolve_missing _ outside, List.getElem?_eq_none outside] at hit
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
      obtain ⟨⟨found, after⟩, check, rfl⟩ := ran
      have keep : after.arena = s.arena := (State.occurs_preserves check).marked marked
      cases found
      · change trailBound (after.arena.install _ _) ≤ _
        rw [keep]
        exact install_bound ranked free _
      · change trailBound after.arena ≤ _
        rw [keep]
        exact Nat.le_refl _

end Blood.Compiler.Infer.Unify
