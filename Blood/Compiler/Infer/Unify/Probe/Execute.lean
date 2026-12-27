import Blood.Compiler.Infer.Unify.Probe.Bounds

namespace Blood.Compiler.Infer.Unify.Probe
open Occurs (State)
open Unify.Step (Env)
open Unify.Source (Scope read dest seen)
open Prove.Source.Typed.Control (Query Stmt Routine Exit unbind)

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- Resolve once, pass its updated receiver to the caller, and strip
read views from the returned ID. -/
def lookup (lib : Library) (s : State) (ns : List Ty) (t : TypeId) : Option (TypeId × State) := do
  let (x, post) ← lib.resolve s ns t
  return (← lib.strip ns x .read, post)

/-- A depth of zero returns false before looking at either type. -/
def run (lib : Library) (g : Goal) (s : State) (m : Memo) : Nat → Option Answer
  | 0 => some (false, s, m)
  | n+1 => do
    let (l, first) ← lookup lib s g.nodes g.left
    let (r, post) ← lookup lib first g.nodes g.right
    checkRows lib ⟨g, n, ⟨l, r⟩⟩ post m

variable (lib : Library) (g : Goal) (n : Nat) (s : State) (m : Memo)

private theorem left :
    (Query.runtime (runtime lib)).act (Γ := ("below", Source.Kind.size) :: args)
      (.base (.head dest (read "types") (read "a"))) (n, initial g (n+1) s m) = do
      let (l, post) ← lookup lib s g.nodes g.left
      return (l, n, initial g (n+1) post m) := by
  simp [Query.runtime, runtime, act, lookup, Source.dest, Source.read, Source.meaning,
    Prove.Source.resolve, Prove.Source.Ref.get, Prove.Source.Ref.set, Prove.Source.Typed.Term.eval,
    initial, Option.bind_assoc]

private theorem right (l : TypeId) :
    (Query.runtime (runtime lib)).act
      (Γ := ("ra", Source.Kind.ty) :: ("below", Source.Kind.size) :: args)
      (.base (.head dest (read "types") (read "b"))) (l, n, initial g (n+1) s m) = do
      let (r, post) ← lookup lib s g.nodes g.right
      return (r, l, n, initial g (n+1) post m) := by
  simp [Query.runtime, runtime, act, lookup, Source.dest, Source.read, Source.meaning,
    Prove.Source.resolve, Prove.Source.Ref.get, Prove.Source.Ref.set, Prove.Source.Typed.Term.eval,
    initial, Option.bind_assoc]

/-- During the positive branch the subtraction is safe and the child
budget is exactly the predecessor. -/
private theorem positive :
    scalar.body.run (Query.runtime (runtime lib)) 0 (initial g (n+1) s m) =
      returned (initial g (n+1)) (run lib g s m (n+1)) := by
  have sub : Prove.Source.Typed.Term.eval (runtime lib).toMeaning
      (.two .sub (read "budget") (.lit .one64)) (initial g (n+1) s m) = some n := by
    simp [Prove.Source.Typed.Term.eval, runtime, Source.meaning, Source.read,
      Prove.Source.resolve, Prove.Source.Ref.get, initial]
  have check : Prove.Source.Typed.Term.eval (runtime lib).toMeaning
      (.two .sizeEq (read "budget") (.lit .zero64)) (initial g (n+1) s m) = some false := rfl
  rw [scalar, Stmt.run, run]
  erw [check]
  simp only [Option.bind_eq_bind, Option.bind_some, id_eq, Bool.false_eq_true, ↓reduceIte]
  rw [Stmt.run]
  erw [sub]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Stmt.run, left]
  cases lookup lib s g.nodes g.left with
  | none => rfl
  | some pair =>
    obtain ⟨l, first⟩ := pair
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    rw [Stmt.run, right]
    cases lookup lib first g.nodes g.right with
    | none => rfl
    | some pair =>
      obtain ⟨r, post⟩ := pair
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      erw [resolved_eq lib ⟨g, n, ⟨l, r⟩⟩ post m]
      cases checkRows lib ⟨g, n, ⟨l, r⟩⟩ post m <;> rfl

theorem scalar_eq :
    scalar.runMut (Query.runtime (runtime lib)) 0 (initial g n s m) =
      encode (initial g n) (run lib g s m n) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Routine.runMut, positive]
    cases run lib g s m (n+1) <;> rfl

/-- The wrapper supplies a fresh allowance and a depth equal to the table length. -/
theorem outer_eq :
    outer.runMut (Query.runtime (runtime lib)) 0 (s, g.nodes, g.sigs, g.left, g.right, ()) =
      (lib.child s g.nodes g.sigs .fresh g.left g.right g.nodes.length).map fun (yes, post, _) =>
        (yes, post, g.nodes, g.sigs, g.left, g.right, ()) := by
  have call : (Query.runtime (runtime lib)).act (Γ := ("seen", Source.Kind.memo) :: outerArgs)
      (.base (.invoke dest (read "types") (read "sigs") seen (.child (read "a") (read "b"))
        (.one .count (read "types")))) (Memo.fresh, s, g.nodes, g.sigs, g.left, g.right, ()) = (do
    let (yes, post, next) ← lib.child s g.nodes g.sigs .fresh g.left g.right g.nodes.length
    return (yes, next, post, g.nodes, g.sigs, g.left, g.right, ())) := rfl
  have fresh : Prove.Source.Typed.Term.eval (Γ := outerArgs) (runtime lib).toMeaning
      (.call .fresh .nil) (s, g.nodes, g.sigs, g.left, g.right, ()) = some Memo.fresh := rfl
  rw [Routine.runMut, outer, Stmt.run]
  erw [fresh]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Stmt.run, call]
  cases lib.child s g.nodes g.sigs .fresh g.left g.right g.nodes.length <;> rfl

end Blood.Compiler.Infer.Unify.Probe
