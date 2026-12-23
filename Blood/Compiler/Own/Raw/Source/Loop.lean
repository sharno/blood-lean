import Blood.Compiler.Own.Raw.Source.Forward

namespace Blood.Compiler.Own.Raw.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Overlap (Key)
open Intern (Base base)
open Surface (Expr)

set_option maxRecDepth 8192

/-- Scope held between iterations. -/
abbrev running (Γ : language.Scope) : language.Scope :=
  ("cur", .pathId) :: ("tree", .mutTree) :: Γ

/-- The shared assignment uses the current path, not the initial one. -/
def advance {Γ : language.Scope} : Loop (("step", .step) :: running Γ) :=
  .assign (.tail (by decide) (.head (name := "cur"))) <|
    .child (.tail (by decide) (.tail (by decide) .head))
      (.var (.tail (by decide) (.head (name := "cur")))) (.var (.head (name := "step")))

/-- Capture the actual loop input, then return the final cursor. -/
def walk {Γ : language.Scope} (xs : Term (running Γ) .slice) : Forward (running Γ) :=
  .act (.forEach "step" xs advance) (.result (.var (.head (name := "cur"))))

/-- Arguments to own_path_intern. -/
abbrev internArgs : language.Scope := [("root", .root), ("steps", .slice)]

/-- Arguments to own_path_extend. -/
abbrev extendArgs : language.Scope := [("base", .pathId), ("extra", .slice)]

/-- The first cursor comes from the checked mutating root call. -/
def intern : Wrapper internArgs :=
  ⟨"own_path_intern", .bind "cur" (.root .head (read "root")) (walk (read "steps"))⟩

/-- The supplied cursor is used directly. -/
def extend : Wrapper extendArgs :=
  ⟨"own_path_extend", .bind "cur" (.value (read "base")) (walk (read "extra"))⟩

/-- Contracts for the actual nested calls. -/
structure LinkedImports (lib : Imports) : Prop where
  /-- Sparse indices fit the growth arithmetic. -/
  root : ∀ s r, Sized r → lib.root s r = some (s.root r)
  /-- Every projection on a table with space for one more row. -/
  child : ∀ s i x, s.Aligned → s.Room → Ordered s.paths → lib.child s i x = s.child i x

/-- Physical invariants tracked without assuming a successful cursor
lookup, so an invalid ordinal can return none in the theorem below. -/
structure Ready (s : State) (budget : Nat) : Prop where
  /-- Equal physical column lengths. -/
  align : s.Aligned
  /-- Parent paths precede all children. -/
  ordered : Ordered s.paths
  /-- Sufficient space for the remaining misses. -/
  room : s.paths.length + budget < 2^32 - 1

variable {Γ : language.Scope} {lib : Imports} {s : State} {budget : Nat}

theorem Ready.space (ok : Ready s budget) : s.Room := by
  have := ok.room
  unfold State.Room
  omega

theorem Ready.root (ok : Ready s (budget + 1)) (r : Root) :
    Ready (s.root r).state budget := by
  refine ⟨?_, ok.ordered.root r, ?_⟩
  · have align : s.paths.length = s.lists.length := ok.align
    rw [State.root]
    cases s.rootOpt r <;> simp [State.addRoot, State.Aligned, align]
  · have := ok.room
    rw [State.root]
    cases s.rootOpt r <;> simp [State.addRoot] <;> omega

theorem Ready.child (ok : Ready s (budget + 1)) {i : Id} {x : Key} {out : Answer}
    (run : s.child i x = some out) : Ready out.state budget := by
  have order := ok.ordered.child (i := i) run
  have aligned := ok.align
  have room := ok.room
  rw [State.child] at run
  cases hit : s.children ⟨i, x⟩ with
  | some id =>
    rw [hit] at run
    cases run
    exact ⟨aligned, order, by simp; omega⟩
  | none =>
    simp only [hit, State.addChild, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨parent, _, after, ⟨prior, _, eq⟩, done⟩ := run
    cases eq
    cases done
    exact ⟨by simp [State.Aligned] at aligned ⊢; exact aligned, order, by simp; omega⟩

/-- One lexical iteration changes exactly the current tree and id. -/
def iteration (lib : Imports) (env : Env (running Γ)) (x : Key) :
    Option (Env (running Γ)) :=
  (advance.run lib (x, env)).map Prod.snd

theorem iteration_exact (linked : LinkedImports lib) (args : Env Γ)
    (ok : Ready s budget) (i : Id) (x : Key) :
    iteration lib (Γ := Γ) (i, s, args) x =
      (s.child i x).map fun out => (out.id, out.state, args) := by
  simp [iteration, advance, Loop.run, Rhs.eval, Prove.Source.Typed.Term.eval, Ref.get, Ref.set,
    linked.child _ _ _ ok.align ok.space ok.ordered]
  cases s.child i x <;> rfl

theorem loop_exact (linked : LinkedImports lib) (args : Env Γ) (i : Id) (xs : List Key)
    (ok : Ready s xs.length) :
    xs.foldlM (iteration (Γ := Γ) lib) (i, s, args) =
      (s.extend i xs).map fun out => (out.id, out.state, args) := by
  induction xs generalizing s i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons, iteration_exact linked args ok, State.extend, List.foldlM_cons]
    cases hit : s.child i x with
    | none => rfl
    | some next => exact ih next.id (ok.child hit)

theorem walk_exact (linked : LinkedImports lib) (args : Env Γ) (i : Id) {xs : List Key}
    {input : Term (running Γ) .slice}
    (readSlice : input.eval (meaning unavailable) (i, s, args) = some xs)
    (ok : Ready s xs.length) :
    (walk input).run lib (i, s, args) =
      (s.extend i xs).map fun out => ((out.id, out.state, args), out.id) := by
  have step := loop_exact (Γ := Γ) linked args i xs ok
  unfold iteration at step
  rw [walk, Forward.run, Loop.run, readSlice]
  simp only [Option.bind_eq_bind, Option.bind_some, step]
  cases s.extend i xs <;> rfl

theorem extend_exact (linked : LinkedImports lib) (i : Id) (xs : List Key)
    (ok : Ready s xs.length) : extend.run lib s (i, xs, ()) = s.extend i xs := by
  have steps := walk_exact (Γ := extendArgs) (input := read "extra")
    linked (i, xs, ()) i rfl ok
  simp [extend, Wrapper.run, Forward.run, Rhs.eval, read, Prove.Source.Typed.Term.eval,
    Ref.get, resolve] at steps ⊢
  erw [steps]
  cases s.extend i xs <;> rfl

theorem intern_exact (linked : LinkedImports lib) {a : Address} (size : Sized a.root)
    (ok : Ready s (a.steps.length + 1)) :
    intern.run lib s (a.root, a.steps, ()) = s.intern a := by
  have steps := walk_exact (Γ := internArgs) (input := read "steps")
    linked (a.root, a.steps, ()) (s.root a.root).id rfl (ok.root a.root)
  simp [intern, Wrapper.run, Forward.run, Rhs.eval, read, Prove.Source.Typed.Term.eval,
    Ref.get, Ref.set, resolve, linked.root s _ size] at steps ⊢
  erw [steps]
  unfold State.intern
  cases (s.root a.root).state.extend (s.root a.root).id a.steps <;> rfl

end Blood.Compiler.Own.Raw.Source
