import Blood.Compiler.Infer.Bind.Source.Dispatch

namespace Blood.Compiler.Infer.Solver
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning prepend)
open Prove.Source.Typed.Control (Actions Runtime Output Stmt Fallible Transfer dropBindings)
open Occurs (State)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {lib : Library} {s : State} {f : Frame} {t : TypeId} {v : Var}

/-- Compose both lookups with the dispatch proof. Every phase receives
the previous phase's post-state. The original arguments are preserved. -/
theorem execute (linked : Implements lib) {nodes : List Ty} (ok : Valid nodes s)
    (inside : v.index < s.arena.table.rows.slots.length) (t : TypeId) :
    bindCode.exec (runtime lib) 0 (s, nodes, v, t, ()) =
      (s.bindVar nodes v t).map fun out => (out.1, out.2, nodes, v, t, ()) := by
  let a := s.arena
  let b := (a.lookup v).2
  let c := (b.resolve nodes t).2
  let f : Frame := ⟨nodes, v, t, (a.lookup v).1, (b.resolve nodes t).1⟩
  obtain ⟨_, root, path⟩ := ok.ready.forest v inside
  have ab := Arena.lookup_equiv path
  have ac := ab.trans ((ok.ready.equivalent ab).resolve_equiv t)
  have well : Valid f.nodes ⟨c, s.scratch⟩ := ok.after ac ok.stamps
  have atRoot : f.root.index < c.table.rows.slots.length := by
    have hit : f.root = root := Table.lookup path
    rw [hit, ac.count]
    exact path.root.valid
  obtain ⟨out, answer, flag, ran, done⟩ := dispatch_exact linked well atRoot
  have query : s.bindVar nodes v t = some out := answer
  rw [query, Option.map_some]
  have look := linked.resolve (s.arena.lookup v).2 nodes t (ok.room.after ab).hops
  simp only [Frame.env, f, a, b, c, runtime, meaning, Arena.lookup] at ran
  simp only [Arena.lookup] at look
  simp [bindCode, Fallible.exec, Fallible.run, runtime, meaning, read, dest, resolve,
    Ref.get, Ref.set, act, unary, Prove.Source.Typed.Term.eval, Fallible.pop, Fallible.proceed,
    dropBindings, linked.find, look, ran]
  cases flag <;> simp [Rule.close] at done ⊢ <;> exact done

end Blood.Compiler.Infer.Solver
