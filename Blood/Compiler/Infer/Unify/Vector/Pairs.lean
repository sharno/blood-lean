import Blood.Compiler.Infer.Unify.Solve

namespace Blood.Compiler.Infer.Unify.Vector
open Occurs (State)

/-- Only the type ID of each parameter is submitted for unification.
The calling procedure checks the sequence of binder modes separately. -/
abbrev Params := List (Binder × Nat)

/-- Pairs compared by infer_unify_list. -/
def items (xs ys : List Nat) : List Pair :=
  List.zipWith (fun i j => ⟨⟨i⟩, ⟨j⟩⟩) xs ys

/-- Pairs compared by infer_unify_params. -/
def parameters (ps qs : Params) : List Pair :=
  List.zipWith (fun p q => ⟨⟨p.2⟩, ⟨q.2⟩⟩) ps qs

/-- Run the next comparison only after a normal result. -/
def follow (first : Option Result) (rest : State → Memo → Option Result) : Option Result := do
  let out ← first
  match out.answer with
  | .ok () => rest out.state out.memo
  | .error _ => return out

variable {g : Goal} {s : State} {m : Memo} {go : Go} {xs ys : List Pair} {rel : Types.Rel}
  {ps qs : Params} {x y : Nat}

/-- The last comparison returns its complete state even on error. -/
theorem singleton (go : Go) (g : Goal) (rel : Types.Rel) (p : Pair) (s : State) (m : Memo) :
    siblings go g rel [p] s m = go s m (g.atPair p rel) := by
  rw [siblings]
  cases go s m (g.atPair p rel) with
  | none => rfl
  | some result =>
    obtain ⟨answer, _, _⟩ := result
    cases answer <;> rfl

theorem append (go : Go) (g : Goal) (rel : Types.Rel) (xs ys : List Pair) (s : State) (m : Memo) :
    siblings go g rel (xs ++ ys) s m =
      follow (siblings go g rel xs s m) (siblings go g rel ys) := by
  induction xs generalizing s m with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append, siblings, siblings]
    cases go s m (g.atPair p rel) with
    | none => rfl
    | some result =>
      obtain ⟨answer, post, next⟩ := result
      cases answer with
      | error _ => rfl
      | ok _ => exact ih post next

/-- Splitting off the return type is legitimate only if the parameter
counts agree. No parameter may be compared with the other result. -/
theorem signature (equal : ps.length = qs.length) (x y : Nat) :
    items (ps.map Prod.snd ++ [x]) (qs.map Prod.snd ++ [y]) =
      parameters ps qs ++ [⟨⟨x⟩, ⟨y⟩⟩] := by
  unfold items parameters
  rw [List.zipWith_append (by simpa using equal), List.zipWith_map]
  rfl

theorem result_last (equal : ps.length = qs.length) (x y : Nat) :
    siblings go g .exact (items (ps.map Prod.snd ++ [x]) (qs.map Prod.snd ++ [y])) s m =
      follow (siblings go g .exact (parameters ps qs) s m) (fun t next =>
        go t next (g.atPair ⟨⟨x⟩, ⟨y⟩⟩ .exact)) := by
  rw [signature equal, append]
  exact congrArg (follow _) (funext fun t => funext fun next => singleton ..)

end Blood.Compiler.Infer.Unify.Vector
