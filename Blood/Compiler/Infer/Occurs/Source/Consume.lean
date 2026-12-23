import Blood.Compiler.Infer.Occurs.Source.Children

namespace Blood.Compiler.Infer.Occurs.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Routine Exit thenDo unbind dropBindings inject
  repeatMatch repeatIndex resume)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {lib : Library}

/-- Status of the conditional that tests a fresh stamp. -/
def status : Step → Exit Bool
  | .advance => .normal
  | .found => .yielded true

/-- A successful mark either runs the lookup embedded in the comparison
or appends a full row of children. The post-state of a false comparison
still includes the effects of lookup. -/
theorem consume_exact (linked : Implements lib) (n : Nat) (f : Frame) (s : State)
    (i : Nat) (cur : TypeId) {row : Ty} (hit : f.nodes[cur.index]? = some row)
    (slot : cur.index < s.scratch.seen.length) (enough : row.children.length ≤ n)
    (room : s.scratch.work.length + row.children.length < 2^64) :
    let out := State.expand ⟨s.arena, s.scratch.mark cur.index⟩ f.needle row
    consume.run (runtime lib) n (f.row s i cur) = some (status out.1, f.row out.2 i cur) := by
  dsimp only
  have kids := children_exact linked n f i cur hit
    ⟨s.arena, s.scratch.mark cur.index⟩ enough room
  simp only [runtime, meaning, Frame.enum, Frame.row, Frame.entry, Frame.loop, Frame.head, Frame.inputs,
    Scratch.mark] at kids
  simp [consume, Stmt.run, Prove.Source.Typed.Term.eval, runtime, meaning, act, ref, read, resolve,
    Ref.get, Ref.set, thenDo, unary, binary, select, Frame.row, Frame.entry, Frame.loop, Frame.head,
    Frame.inputs, slot, hit, State.expand]
  cases var : variableOf row with
  | none => simp [unbind, kids, status, Scratch.enqueue, Scratch.mark]
  | some v =>
    simp [find, Prove.Source.Typed.Term.eval, Ref.get, Ref.set, prepend, dropBindings,
      linked.find, inject, Arena.lookup, Scratch.mark, status]
    by_cases eq : (s.arena.table.find v).1 = f.needle <;> simp [eq]

end Blood.Compiler.Infer.Occurs.Source
