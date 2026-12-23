import Blood.Compiler.Signature.Vector.Program

namespace Blood.Compiler.Signature.Vector
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)

/-- Physical stack indices are in insertion order. The abstract
algorithm uses the reverse order so it can examine the head first. -/
inductive Points (kept : List ParamPath) : List Nat → List ParamPath → Prop where
  /-- Empty in both representations. -/
  | empty : Points kept [] []
  /-- Every pushed index refers to its path in the retained prefix. -/
  | push {stack paths i p} (prev : Points kept stack paths) (readAt : kept[i]? = some p) :
      Points kept (stack ++ [i]) (p :: paths)

/-- The second formal is either the mode or a second mutable vector. -/
abbrev Arg (f : Form) := Code.Value (extra f).2

/-- Local values remaining after the range variable is popped. -/
abbrev state {f : Form} (n w : Nat) (stack : List Nat) (ps : List ParamPath) (arg : Arg f) :
    Env (cursors f) := (w, stack, n, ps, arg, ())

/-- Physical vector and both cursors at the beginning of a step. -/
abbrev frame {f : Form} (n r w : Nat) (stack : List Nat) (ps : List ParamPath) (arg : Arg f) :
    Env (current f) := (r, state n w stack ps arg)

variable {eq : Equality} {lib : Calls} {sorter : Sorter} {imports : Imports}
    {f : Form} {n r w fuel : Nat} {ps kept gap rest paths : List ParamPath}
    {p q : ParamPath} {stack : List Nat} {arg : Arg f}

theorem Points.extend (valid : Points kept stack paths) (x : ParamPath) :
    Points (kept ++ [x]) stack paths := by
  induction valid with
  | empty => exact .empty
  | push _ hit ih =>
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hit
    exact .push ih ((List.getElem?_append_left bound).trans hit)

theorem Points.add (valid : Points kept stack paths) (x : ParamPath) :
    Points (kept ++ [x]) (stack ++ [kept.length]) (x :: paths) :=
  .push (valid.extend x) List.getElem?_concat_length

theorem read_front {i : Nat} (hit : kept[i]? = some q) (tail : List ParamPath) :
    (kept ++ tail)[i]? = some q := by
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hit
  exact (List.getElem?_append_left bound).trans hit

theorem read_boundary {α : Type} (before : List α) (value : α) (tail : List α) :
    (before ++ value :: tail)[before.length]? = some value := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Replace a slot between a preserved prefix and suffix. -/
theorem exchange_boundary (before tail : List ParamPath) (x y : ParamPath) :
    exchange (before ++ x :: tail) before.length y = some (x, before ++ y :: tail) := by
  rw [exchange_at (read_boundary _ _ _), List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
  rfl

end Blood.Compiler.Signature.Vector
