import Blood.Compiler.Infer.Occurs.Machine
import Blood.Compiler.Infer.Union.Model

namespace Blood.Compiler.Infer

/-- A failure keeps the modified scratch and any transactional writes. -/
abbrev Response := Except UnifyErr Unit × Occurs.State

/-- A missing physical row is an explicit no-op in bind_var. -/
def Arena.install (a : Arena) (r : Var) (t : TypeId) : Arena :=
  match a.table.setSlot r.index (.bound t) with
  | none => a
  | some table => { a with table := table }

namespace Occurs.State

/-- Keep the current scratch across a procedure that acts only on the arena. -/
def liftArena (s : State) (result : Attempt) : Response :=
  (result.1, ⟨result.2, s.scratch⟩)

/-- Assignment is delayed until after the whole occurs check. -/
def finish (s : State) (r : Var) (target : TypeId) (cycle : Bool) : Response :=
  if cycle then (.error (.cycle r target), s)
  else (.ok (), { s with arena := s.arena.install r target })

/-- The canonical target chooses between merging two classes and
writing a concrete head. Missing ids carry the original diagnostic. -/
def bindHead (s : State) (nodes : List Ty) (r : Var) (target : TypeId) : Option Response :=
  match nodes[target.index]? with
  | none => some (.error (.mismatch (s.arena.name r) target), s)
  | some row =>
    match variableOf row with
    | some other => some (s.liftArena (s.arena.unionVars r other))
    | none => do
      let (found, post) ← s.occurs nodes r target
      return post.finish r target found

/-- Root lookup happens before resolving the target and may compress
the same chain that resolution will visit. -/
def bindVar (s : State) (nodes : List Ty) (v : Var) (ty : TypeId) : Option Response :=
  let (root, a) := s.arena.lookup v
  let (target, b) := a.resolve nodes ty
  bindHead ⟨b, s.scratch⟩ nodes root target

end Occurs.State
end Blood.Compiler.Infer
