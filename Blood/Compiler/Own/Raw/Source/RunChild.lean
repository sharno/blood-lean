import Blood.Compiler.Own.Raw.Source.Write

namespace Blood.Compiler.Own.Raw.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Overlap (Key)
open Intern (Base base)
open Surface (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

variable {s : State} {up : Id} {p : Path} {xs : List Id}

/-- A path at index i can have followed at most i parent links. -/
theorem path_depth {up : Id} {p : Path} (order : Ordered s.paths) (found : s.paths[up.index]? = some p) :
    p.steps.length ≤ up.index := by
  have linked := order _ _ found
  unfold Linked at linked
  cases parent : p.up with
  | none =>
    rw [parent] at linked
    simp [show p.steps = [] from linked]
  | some prev =>
    rw [parent] at linked
    obtain ⟨earlier, prior, x, read, edge⟩ := linked
    have shorter := path_depth (up := prev) order read
    have equal : p.steps = prior.steps ++ [x] := congrArg Address.steps edge
    rw [equal, List.length_append, List.length_singleton]
    omega
termination_by up.index

theorem copy_exact (lookup : Lookup) (x : Key) (found : s.paths[up.index]? = some p)
    (list : s.lists[up.index]? = some xs) (room : s.Room) (order : Ordered s.paths) :
    copy.run lookup (keyEnv s up x) =
      some (keyEnv (s.appended up p xs x) up x, s.freshId) := by
  have depth := path_depth order found
  have within := (List.getElem?_eq_some_iff.mp found).choose
  have capacity : p.steps.length + 1 < 2^64 := by unfold State.Room at room; omega
  have assigned := flags_exact lookup x found list room
  unfold copiedEnv keyEnv at assigned
  simp [copy, Body.run, Effect.run, keyEnv, parent, Prove.Source.Typed.Term.eval,
    unary, binary, literal, meaning, read, resolve, Ref.get, Ref.set, found, -Nat.reducePow,
    capacity, assigned]

/-- The child routine agrees on successful lookups and cache misses,
including missing parent ids. It imports no other ownership routine. -/
theorem child_exact (lookup : Lookup) (up : Id) (x : Key)
    (align : s.Aligned) (room : s.Room) (order : Ordered s.paths) :
    child.run lookup s (up, x, ()) = s.child up x := by
  cases hit : s.children ⟨up, x⟩ with
  | some id =>
    simp [Function.run, child, Body.run, Prove.Source.Typed.Term.eval, meaning, unary, binary,
      read, resolve, Ref.get, hit, State.child]
  | none =>
    cases found : s.paths[up.index]? with
    | none =>
      simp [Function.run, child, Body.run, copy, Prove.Source.Typed.Term.eval, meaning, unary,
        binary, read, resolve, Ref.get, hit, State.child, parent, found]
    | some p =>
      have bound : up.index < s.lists.length := by
        rw [← show s.paths.length = s.lists.length from align]
        exact (List.getElem?_eq_some_iff.mp found).choose
      have list := List.getElem?_eq_getElem bound
      have done := copy_exact lookup x found list room order
      unfold keyEnv at done
      simp [Function.run, child, Body.run, Prove.Source.Typed.Term.eval, meaning, unary, binary,
        read, resolve, Ref.get, hit, State.child, found, State.add_eq list, done]

end Blood.Compiler.Own.Raw.Source
