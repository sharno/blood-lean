import Blood.Compiler.Own.Raw.Source.Child

namespace Blood.Compiler.Own.Raw.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Overlap (Key)
open Intern (Base base)
open Surface (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- Environment after evaluating OwnStepKey. -/
def keyEnv (s : State) (up : Id) (x : Key) : Env keyed := (⟨up, x⟩, s, up, x, ())

/-- The copied parent vector, after appending one new projection. -/
def copiedEnv (s : State) (up : Id) (x : Key) (p : Path) : Env copied :=
  (p.steps ++ [x], up.index, keyEnv s up x)

/-- All values explicitly captured before the first write. -/
def fieldEnv (s : State) (up : Id) (x : Key) (p : Path) (id : Id) : Env fields :=
  (id, p.linearEnum, p.linear, p.deref || x == .deref, p.element || x == .element,
    p.root, copiedEnv s up x p)

variable {s : State} {up : Id} {p : Path} {xs : List Id}

/-- The new row starts with fresh times. The source reads the parent
adjacency from the already-extended list of child vectors. -/
theorem install_exact (lookup : Lookup) (x : Key) (list : s.lists[up.index]? = some xs)
    (p : Path) :
    installChild.run lookup (fieldEnv s up x p s.freshId) =
      some (fieldEnv (s.appended up p xs x) up x p s.freshId, s.freshId) := by
  have within := (List.getElem?_eq_some_iff.mp list).choose
  simp [installChild, Body.run, Effect.run, Record.eval, childRecord, fieldEnv, copiedEnv,
    keyEnv, Prove.Source.Typed.Term.eval, unary, binary, literal, meaning,
    tree, read, resolve, Ref.get, Ref.set, List.getElem?_append_left within, list,
    List.set_append_left _ _ within]
  rfl

private theorem is_element (x : Key) : (select .element x).isSome = (x == .element) := by
  cases x <;> rfl

private theorem is_deref (x : Key) : (select .deref x).isSome = (x == .deref) := by
  cases x <;> rfl

private theorem or_eval (a b : Bool) :
    (if a = true then some a else some b) = some (a || b) := by cases a <;> rfl

theorem id_eq (room : s.Room) : s.freshId = ⟨s.paths.length⟩ := by
  have bound : s.paths.length < 2^32 := by unfold State.Room at room; omega
  rw [State.freshId, State.raw, UInt32.toNat_ofNat', Nat.mod_eq_of_lt bound]

/-- Fresh id formation, short-circuit flags and all repeated parent
reads agree with the single copied row. -/
theorem flags_exact (lookup : Lookup) (x : Key) (readPath : s.paths[up.index]? = some p)
    (list : s.lists[up.index]? = some xs) (room : s.Room) :
    flags.run lookup (copiedEnv s up x p) =
      some (copiedEnv (s.appended up p xs x) up x p, s.freshId) := by
  have bound : s.paths.length < 2^32 := by unfold State.Room at room; omega
  have installed := install_exact lookup x list p
  unfold fieldEnv copiedEnv keyEnv at installed
  rw [id_eq room] at installed ⊢
  simp [flags, Body.run, copiedEnv, keyEnv, parent, Prove.Source.Typed.Term.eval,
    unary, binary, meaning, read, resolve, Ref.get, readPath, or_eval, -Nat.reducePow, bound]
  erw [is_element x, is_deref x, installed]
  rfl

end Blood.Compiler.Own.Raw.Source
