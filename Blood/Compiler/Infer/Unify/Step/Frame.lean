import Blood.Compiler.Infer.Unify.Step.Code

namespace Blood.Compiler.Infer.Unify.Step
open Occurs (State)
open Prove.Source.Typed.Control (Transfer Fallible dropBindings)

/-- Lexical bindings paired with the two mutable parameters. -/
abbrev Env := Prove.Source.Environment Source.Value

/-- An input to the step, in the source parameter order. -/
def env (s : State) (m : Memo) (g : Goal) : Env args :=
  (s, g.nodes, g.sigs, m, g.left, g.right, g.rel, ())

/-- The original IDs remain in scope when comparing the resolved ones. -/
structure Frame where
  /-- Immutable call arguments. -/
  original : Goal
  /-- Resolved left and right type IDs. -/
  pair : Pair

/-- Select just the resolved parameters for subcalls and errors. -/
def Frame.goal (f : Frame) : Goal := f.original.atPair f.pair f.original.rel

/-- Scope immediately after the resolver calls. -/
def Frame.resolved (f : Frame) (s : State) (m : Memo) : Env heads :=
  (f.pair.right, f.pair.left, env s m f.original)

/-- Scope during the bounds check. -/
def Frame.indexed (f : Frame) (s : State) (m : Memo) : Env offsets :=
  (f.pair.right.index, f.pair.left.index, f.resolved s m)

/-- Scope during the comparison. -/
def Frame.loaded (f : Frame) (s : State) (m : Memo) (a b : Ty) : Env rows :=
  (b, a, f.indexed s m)

/-- Both ordinary completion and an explicit return are public successes. -/
def answer : Transfer UnifyErr Unit → Except UnifyErr Unit
  | .leave | .value () => .ok ()
  | .failed e => .error e

/-- A continuation never sees these locals again. Only the two mutable
parameters and the exact result can escape the procedure. -/
def observe {Γ : Source.Scope} (pull : Env Γ → Env args)
    (run : Option (Transfer UnifyErr Unit × Env Γ)) : Option Result :=
  run.map fun (flag, post) =>
    let base := pull post
    ⟨answer flag, base.1, base.2.2.2.1⟩

/-- Drop two resolved heads. -/
def fromHeads (t : Env heads) : Env args := t.2.2

/-- Drop two physical offsets. -/
def fromOffsets (t : Env offsets) : Env args := fromHeads t.2.2

/-- Drop the two body rows. -/
def fromRows (t : Env rows) : Env args := fromOffsets t.2.2

/-- Drop the memoization decision and the key. -/
def fromCache (t : Env cache) : Env args := fromRows t.2.2

/-- Result of the typed program with the specified imports. -/
def execute (lib : Library) : Go := fun s m g =>
  observe id (code.run (runtime lib) 0 (env s m g))

theorem execute_eq (lib : Library) (s : State) (m : Memo) (g : Goal) :
    execute lib s m g = (code.exec (runtime lib) 0 (env s m g)).map fun (result, post) =>
      ⟨result, post.1, post.2.2.2.1⟩ := by
  unfold execute observe Fallible.exec
  cases code.run (runtime lib) 0 (env s m g) with
  | none => rfl
  | some run =>
    obtain ⟨flag, _⟩ := run
    cases flag <;> rfl

end Blood.Compiler.Infer.Unify.Step
