import Blood.Compiler.Infer.Occurs.Source.Code

namespace Blood.Compiler.Infer.Occurs.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Routine Exit thenDo unbind dropBindings inject
  repeatMatch repeatIndex resume)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {lib : Library}

/-- Stable locals captured by the indexed and child loops. -/
structure Frame where
  /-- Body table. -/
  nodes : List Ty
  /-- Original search variable. -/
  var : Var
  /-- Initial request. -/
  ty : TypeId
  /-- Resolved representative. -/
  needle : Var
  /-- First resolved type id. -/
  first : TypeId

/-- The argument frame before any local allocation. -/
abbrev Frame.inputs (f : Frame) (s : State) : Environment Value args :=
  (s, f.nodes, f.var, f.ty, ())

/-- The caller's fast-path frame. -/
abbrev Frame.head (f : Frame) (s : State) : Environment Value initial :=
  (f.first.index, f.first, f.needle, f.inputs s)

/-- The generation in the local variable agrees with the table. -/
abbrev Frame.loop (f : Frame) (s : State) : Environment Value loopArgs :=
  (s.scratch.gen, f.nodes.length, f.head s)

/-- The cursor is passed explicitly by continue. -/
abbrev Frame.entry (f : Frame) (s : State) (i : Nat) : Environment Value cursor :=
  (i, f.loop s)

/-- The variable k is the index of cur. -/
abbrev Frame.row (f : Frame) (s : State) (i : Nat) (cur : TypeId) : Environment Value atRow :=
  (cur.index, cur, f.entry s i)

/-- Child iteration extends the existing queue, retaining the same arena. -/
abbrev Frame.enum (f : Frame) (s : State) (i : Nat) (cur : TypeId) (ci : Nat) :
    Environment Value kids := (ci, f.row s i cur)

/-- The local child binding disappears after each successful append. -/
def runChild (lib : Library) (n : Nat) (x : TypeId × Unit) (env : Environment Value kids) :
    Option (Exit Bool × Environment Value kids) :=
  unbind (pushChild.run (runtime lib) n (x.1, env))

/-- Each guard can fail independently of the option returned by ty_child_at. -/
def testChild (lib : Library) (env : Environment Value kids) : Option (Option (TypeId × Unit)) :=
  (childTest.eval (meaning lib) env).map (select .present)

theorem children_eval (lib : Library) (n : Nat) (env : Environment Value kids) :
    children.run (runtime lib) n env = repeatMatch (testChild lib) (runChild lib n) n env := rfl

theorem test_exact (linked : Implements lib) (f : Frame) (s : State) (i : Nat) (cur : TypeId)
    (ci : Nat) {row : Ty} (hit : f.nodes[cur.index]? = some row) :
    testChild lib (f.enum s i cur ci) =
      some (row.children[ci]?.map fun child => (TypeId.mk child, ())) := by
  simp [testChild, childTest, Prove.Source.Typed.Term.eval, meaning, unary, binary, read, resolve,
    Ref.get, Frame.enum, Frame.row, Frame.entry, Frame.loop, Frame.head, Frame.inputs, hit, linked.child]
  cases row.children[ci]? <;> rfl

theorem runChild_exact (lib : Library) (n : Nat) (f : Frame) (s : State)
    (i : Nat) (cur : TypeId) (ci : Nat) (x : TypeId)
    (length : s.scratch.work.length + 1 < 2^64) (small : ci + 1 < 2^64) :
    runChild lib n (x, ()) (f.enum s i cur ci) =
      some (.normal, f.enum ⟨s.arena, s.scratch.enqueue [x]⟩ i cur (ci+1)) := by
  simp [runChild, pushChild, Stmt.run, Prove.Source.Typed.Term.eval, thenDo, unbind,
    runtime, meaning, act, read, ref, resolve, Ref.get, Ref.set, Frame.enum, Frame.row, Frame.entry,
    Frame.loop, Frame.head, Frame.inputs, length, small, Scratch.enqueue]

end Blood.Compiler.Infer.Occurs.Source
