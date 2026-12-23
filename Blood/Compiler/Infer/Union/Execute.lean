import Blood.Compiler.Infer.Union.Roots
import Blood.Compiler.Infer.Union.Correct

namespace Blood.Compiler.Infer.Rule
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Fallible Stmt Transfer thenDo dropBindings)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {lib : Library} {p : Pairing} {a : Arena}

/-- The preconditions of the second lookup and the merge are preserved
by the first lookup, including on an open trail. -/
theorem space_after (room : Space a) {b : Arena} (same : a.Preserved b) : Space b := by
  unfold Space
  rw [same.undo, same.marks]
  exact room

/-- Imported calls execute left to right. The second sees exactly the
forest returned by the first. -/
theorem execute (linked : Implements lib) (x y : Var) (room : Space a)
    (safe : Safe ((a.lookup x).2.lookup y).2 (a.lookup x).1 ((a.lookup x).2.lookup y).1) :
    unionCode.exec (runtime lib) 0 (a, x, y, ()) =
      some ((a.unionVars x y).1, (a.unionVars x y).2, x, y, ()) := by
  let i : Inputs := ⟨x, y, (a.lookup x).1, ((a.lookup x).2.lookup y).1⟩
  have both := (a.lookup_preserves x).trans ((a.lookup x).2.lookup_preserves y)
  obtain ⟨result, run, done⟩ := roots_exact linked i (space_after room both) safe
  simp only [i, runtime, meaning, Inputs.rootsEnv, Arena.lookup] at run done
  simp [unionCode, Fallible.exec, Fallible.run, Fallible.proceed, Fallible.pop, dropBindings,
    runtime, meaning, act, dest, read, resolve, Ref.get, Ref.set, Prove.Source.Typed.Term.eval,
    linked.find, run, Arena.unionVars, Arena.lookup]
  cases result <;> simp [close] at done ⊢ <;> exact done

/-- Valid forests supply the missing arithmetic hypothesis. The size
of each class, rather than an assumed byte bound, justifies the add. -/
theorem safe_lookups {nodes : List Ty} (ready : Ready nodes a) (ranks : Ranked a)
    {x y : Var} (hx : x.index < a.table.rows.slots.length) (hy : y.index < a.table.rows.slots.length) :
    Safe ((a.lookup x).2.lookup y).2 (a.lookup x).1 ((a.lookup x).2.lookup y).1 := by
  obtain ⟨_, _, first⟩ := ready.forest x hx
  obtain ⟨_, _, second⟩ := ready.forest y hy
  have ab := Arena.lookup_equiv first
  obtain ⟨_, next⟩ := ab.paths second
  have same := ab.trans (Arena.lookup_equiv next)
  obtain ⟨_, lp⟩ := same.paths first
  obtain ⟨_, rp⟩ := same.paths second
  have e₁ : (a.lookup x).1 = _ := Table.lookup first
  have e₂ : ((a.lookup x).2.lookup y).1 = _ := Table.lookup next
  rw [e₁, e₂]
  exact safe_roots (ranks.equivalent ready.forest same) lp.root rp.root

end Blood.Compiler.Infer.Rule
