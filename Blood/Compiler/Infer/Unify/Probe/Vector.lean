import Blood.Compiler.Infer.Unify.Probe.Code

namespace Blood.Compiler.Infer.Unify.Probe
open Prove.Source.Typed.Control (Query Routine Stmt)
open Unify.Step (Env)
open Occurs (State)

/-- Rebuild the caller's locals with both updated parameters. -/
def encode {Γ : Source.Scope} (frame : State → Memo → Env Γ) (out : Option Answer) :
    Option (Bool × Env Γ) :=
  out.map fun (yes, s, m) => (yes, frame s m)

/-- A negative answer stops the walk, carrying the child's updated cache.
The depth stays constant across this vector. -/
def scan (child : Check) (ns : List Ty) (sigs : Signatures) (n : Nat) :
    List Pair → State → Memo → Option Answer
  | [], s, m => some (true, s, m)
  | p :: ps, s, m => do
    let (yes, post, next) ← child s ns sigs m p.left p.right n
    if yes then scan child ns sigs n ps post next else return (false, post, next)

/-- Mismatched arities skip all calls, including any work on the common prefix. -/
def all (child : Check) : CheckList := fun s ns sigs m xs ys n =>
  if xs.length = ys.length then scan child ns sigs n (Vector.items xs ys) s m
  else some (false, s, m)

/-- Lexical environment before the length check. -/
def listEnv (ns : List Ty) (sigs : Signatures) (xs ys : List Nat) (n : Nat)
    (s : State) (m : Memo) : Env listArgs := (s, ns, sigs, m, xs, ys, n, ())

/-- The index binding disappears at the end of each iteration. -/
def visit (lib : Library) (i : Nat) (env : Env listArgs) : Option (Bool × Env listArgs) := do
  let (answer, _, post) ← (runtime lib).act atIndex (i, env)
  return (answer, post)

variable (lib : Library) (ns : List Ty) (sigs : Signatures) (n : Nat)
  {xs ys : List Nat} {i : Nat} {p : Pair}

theorem step (hit : (Vector.items xs ys)[i]? = some p) (s : State) (m : Memo) :
    visit lib i (listEnv ns sigs xs ys n s m) =
      encode (listEnv ns sigs xs ys n) (lib.child s ns sigs m p.left p.right n) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := List.getElem?_zipWith_eq_some.mp hit
  have effect : (runtime lib).act atIndex (i, listEnv ns sigs xs ys n s m) = (do
    let left ← xs[i]?.map TypeId.mk
    let right ← ys[i]?.map TypeId.mk
    let (answer, post, next) ← lib.child s ns sigs m left right n
    return (answer, i, listEnv ns sigs xs ys n post next)) := by
      simp [runtime, act, atIndex, Request.eval, listEnv, Source.read, Source.dest, Source.seen,
        Prove.Source.resolve, Prove.Source.Ref.get, Prove.Source.Ref.set,
        Prove.Source.Typed.Term.eval, Source.meaning, Option.bind_assoc]
  rw [visit, effect, hx, hy]
  dsimp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
  cases lib.child s ns sigs m ⟨x⟩ ⟨y⟩ n <;> rfl

private theorem range (s : State) (m : Memo) :
    Query.all (visit lib) 0 (Vector.items xs ys).length (listEnv ns sigs xs ys n s m) =
      encode (listEnv ns sigs xs ys n) (scan lib.child ns sigs n (Vector.items xs ys) s m) := by
  suffices aux : ∀ (rest : List Pair) (i : Nat) (s : State) (m : Memo),
      (Vector.items xs ys).drop i = rest →
      Query.all (visit lib) i rest.length (listEnv ns sigs xs ys n s m) =
        encode (listEnv ns sigs xs ys n) (scan lib.child ns sigs n rest s m) from
    aux _ 0 s m List.drop_zero
  intro rest
  induction rest with
  | nil => intros; rfl
  | cons p ps ih =>
    intro i t next dropped
    have hit : (Vector.items xs ys)[i]? = some p := by rw [← List.head?_drop, dropped]; rfl
    have tail : (Vector.items xs ys).drop (i + 1) = ps := by rw [← List.tail_drop, dropped]; rfl
    rw [List.length_cons, Query.all, step lib ns sigs n hit, scan]
    cases lib.child t ns sigs next p.left p.right n with
    | none => rfl
    | some out =>
      obtain ⟨yes, post, used⟩ := out
      cases yes with
      | false => rfl
      | true => exact ih _ post used tail

/-- The checked loop has exactly the list semantics for any child,
including a child which updates the receiver or fails to execute. -/
theorem vector_eq (s : State) (m : Memo) (xs ys : List Nat) :
    vector.runMut (Query.runtime (runtime lib)) 0 (listEnv ns sigs xs ys n s m) =
      encode (listEnv ns sigs xs ys n) (all lib.child s ns sigs m xs ys n) := by
  have expr : (Query.runtime (runtime lib)).act (Γ := listArgs)
      (.ask (.andThen (.two .sizeEq (.one .idCount (Source.read "xs"))
        (.one .idCount (Source.read "ys"))) (.every "i" (.lit .zero)
          (.one .idCount (Source.read "xs")) atIndex))) (listEnv ns sigs xs ys n s m) =
      (if decide (xs.length = ys.length) then do
        let (yes, post) ← Query.all (visit lib) 0 xs.length (listEnv ns sigs xs ys n s m)
        return (yes, post)
      else some (false, listEnv ns sigs xs ys n s m)) := rfl
  rw [Routine.runMut, vector, Stmt.run, expr, all]
  by_cases eq : xs.length = ys.length
  · have len : (Vector.items xs ys).length = xs.length := by simp [Vector.items, eq]
    have walk := range (xs := xs) (ys := ys) lib ns sigs n s m
    rw [len] at walk
    rw [decide_eq_true eq, ite_eq_left rfl, ite_eq_left eq, walk]
    cases scan lib.child ns sigs n (Vector.items xs ys) s m <;> rfl
  · rw [decide_eq_false eq, ite_eq_right (by decide), ite_eq_right eq]
    rfl

end Blood.Compiler.Infer.Unify.Probe
