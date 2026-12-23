import Blood.Compiler.Infer.Occurs.Source.Visit
import Blood.Compiler.Infer.Occurs.Transition

namespace Blood.Compiler.Infer.Occurs.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Routine Exit thenDo unbind dropBindings inject
  repeatMatch repeatIndex resume)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {lib : Library}

/-- A stable graph for the duration of one search. -/
def Frame.graph (f : Frame) (a : Arena) : Graph := ⟨f.nodes, a, f.needle⟩

/-- Checked arithmetic for all calls and queue operations. -/
structure Room (nodes : List Ty) (a : Arena) : Prop where
  /-- The sum used by the resolve loop fits. -/
  hops : nodes.length + a.table.rows.slots.length < 2^64
  /-- One queue entry for the seed, then at most one per edge. -/
  queue : 1 + edges nodes < 2^64

variable {f : Frame} {a : Arena} {s : State} {i n : Nat} {t : TypeId}

theorem Room.after {nodes : List Ty} {b : Arena} (room : Room nodes a) (same : Equivalent a b) :
    Room nodes b := ⟨by rw [same.count]; exact room.hops, room.queue⟩

/-- The accounting invariant supplies a bound *before* appending any
children. A missing or previously marked head needs no space. -/
theorem fits (valid : Ready f.nodes a) (room : Room f.nodes a) (same : Equivalent a s.arena)
    (q : Queue (f.graph a) f.first i s.scratch) (enough : (f.graph a).capacity ≤ n) (t : TypeId) :
    Fits f (s.resolve f.nodes t).2 (s.resolve f.nodes t).1 n := by
  intro row hit new
  let g := f.graph a
  have eq : (s.resolve f.nodes t).1.index = g.key t :=
    congrArg TypeId.index (same.resolve valid t)
  rw [eq] at hit new
  have h : g.nodes[g.key t]? = some row := hit
  have debit := Graph.spend (List.getElem?_eq_some_iff.mp h).choose q.large new
  have count := q.budget
  have space : g.capacity < 2^64 := by rw [Graph.capacity_eq]; exact room.queue
  have kids : g.children (g.key t) = row.children.map TypeId.mk := by rw [Graph.children, h]
  change g.remaining (s.scratch.mark (g.key t)) + (g.children (g.key t)).length =
    g.remaining s.scratch at debit
  rw [kids, List.length_map] at debit
  change row.children.length ≤ n ∧ s.scratch.work.length + row.children.length < 2^64
  change s.scratch.work.length + g.remaining s.scratch ≤ g.capacity at count
  change g.capacity ≤ n at enough
  omega

theorem iteration_done (lib : Library) (n : Nat) (f : Frame) (s : State) :
    iteration.run (runtime lib) n (f.entry s s.scratch.work.length) =
      some (.yielded false, f.entry s s.scratch.work.length) := by
  rw [iteration, Stmt.run, Stmt.run]
  simp [Stmt.run, runtime, meaning, thenDo, inject, Prove.Source.Typed.Term.eval, read,
    resolve, Ref.get, unary, binary, Frame.entry, Frame.loop, Frame.head, Frame.inputs]

/-- The fetched id is resolved before consulting the stamp table. A
continue increments the old queue index, not the possibly larger end. -/
theorem iteration_exact (linked : Implements lib) (n : Nat) (f : Frame) (s : State)
    (i : Nat) (t : TypeId) (current : s.scratch.work[i]? = some t)
    (hops : f.nodes.length + s.arena.table.rows.slots.length < 2^64)
    (large : f.nodes.length ≤ s.scratch.seen.length) (room : i+1 < 2^64)
    (available : Fits f (s.resolve f.nodes t).2 (s.resolve f.nodes t).1 n) :
    let out := s.step f.nodes f.needle t
    iteration.run (runtime lib) n (f.entry s i) = some (next i out.1, f.entry out.2 i) := by
  have inside := (List.getElem?_eq_some_iff.mp current).choose
  have ne := Nat.ne_of_lt inside
  have ran := visit_exact linked n f (s.resolve f.nodes t).2 i (s.resolve f.nodes t).1 large
    room available
  simp only [runtime, meaning, Frame.row, Frame.entry, Frame.loop, Frame.head, Frame.inputs,
    State.resolve] at ran
  simp [iteration, Stmt.run, thenDo, unbind, runtime, meaning, act, ref, read, resolve, Ref.get,
    Ref.set, Prove.Source.Typed.Term.eval, unary, binary, Frame.entry, Frame.loop, Frame.head,
    Frame.inputs, ne, current, linked.resolve _ _ _ hops, State.step, State.resolve, ran]

end Blood.Compiler.Infer.Occurs.Source
