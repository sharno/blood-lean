import Blood.Compiler.Types.Program.Children

namespace Blood.Compiler.Types.Program
open Prove.Source (Environment)
open Prove.Source.Typed.Control (repeatMatch Exit resume Routine)

variable {lib : Imports}

/-- A guard makes one source call using the length of the vector so far. -/
def nextChild (lib : Imports) (s : Environment Value collecting) : Option (Option (Nat × Unit)) :=
  (lib.child s.2.1 s.1.length).map (fun c => c.map (·, ()))

/-- Drop the temporary pattern binding after the push. -/
def appendChild (binding : Nat × Unit) (s : Environment Value collecting) :
    Option (Exit (List Nat) × Environment Value collecting) :=
  some (.normal, s.1 ++ [binding.1], s.2)

theorem loop_eq (lib : Imports) (fuel : Nat) (s : Environment Value collecting) :
    collectLoop.run (runtime lib) fuel s =
      repeatMatch (nextChild lib) appendChild fuel s := rfl

/-- The invariant records the materialized prefix. A loop of body
budget zero must still check for the missing final child. -/
theorem collect_prefix (ok : ∀ t i, lib.child t i = some t.children[i]?)
    {t : Ty} {front rest : List Nat} {fuel : Nat}
    (part : t.children = front ++ rest) (enough : rest.length ≤ fuel) :
    collectLoop.run (runtime lib) fuel (front, t, ()) = some (.normal, t.children, t, ()) := by
  rw [loop_eq]
  induction rest generalizing front fuel with
  | nil =>
    have done : t.children = front := by simpa using part
    cases fuel <;> simp [repeatMatch, nextChild, ok, done]
  | cons x rest ih =>
    have h : t.children[front.length]? = some x := by
      rw [part, List.getElem?_append_right (Nat.le_refl _)]
      simp
    cases fuel with
    | zero => simp at enough
    | succ n =>
      rw [repeatMatch]
      simp only [nextChild, ok, h, Option.map_some, Option.bind_eq_bind, Option.bind_some]
      exact ih (front := front ++ [x]) (by simpa using part) (Nat.le_of_succ_le_succ enough)

theorem collect_exact (ok : ∀ t i, lib.child t i = some t.children[i]?)
    (t : Ty) {fuel : Nat} (enough : t.children.length ≤ fuel) :
    collectLoop.run (runtime lib) fuel ([], t, ()) = some (.normal, t.children, t, ()) :=
  collect_prefix ok (front := []) (rest := t.children) rfl enough

private def finishCollection (lib : Imports) (t : Ty) (fuel : Nat) :
    Option (Exit (List Nat) × Environment Value nodeArgs) :=
  Prove.Source.Typed.Control.unbind
    (Prove.Source.Typed.Control.thenDo (collectLoop.run (runtime lib) fuel ([], t, ()))
      (fun s => some (.returned s.1, s)))

private theorem finished (ok : ∀ t i, lib.child t i = some t.children[i]?)
    (t : Ty) {fuel : Nat} (enough : t.children.length ≤ fuel) :
    children.body.run (runtime lib) fuel (t, ()) = some (.returned t.children, t, ()) := by
  have done : finishCollection lib t fuel = some (.returned t.children, t, ()) := by
    rw [finishCollection, collect_exact ok t enough]
    rfl
  cases t <;> first | rfl | exact done

/-- A stored vector bypasses the loop. Other nodes need at most one
iteration per child, even for the return type of a callable. -/
theorem children_exact (ok : ∀ t i, lib.child t i = some t.children[i]?)
    (t : Ty) {fuel : Nat} (enough : t.children.length ≤ fuel) :
    children.run (runtime lib) fuel (t, ()) = some t.children := by
  rw [Routine.run, finished ok t enough]
  rfl

end Blood.Compiler.Types.Program
