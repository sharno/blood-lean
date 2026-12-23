import Blood.Compiler.Infer.Union.Parent

namespace Blood.Compiler.Infer.Rule
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Fallible Stmt Transfer thenDo dropBindings)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {lib : Library} {p : Pairing} {a : Arena}

theorem update_space (loaded : p.Loaded a) (room : Space a) (next : Option Slot) :
    (p.update a next).marks ≠ [] → (p.update a next).undo.length + 1 < 2^64 := by
  intro active
  have bound := (Pairing.changes loaded next).marks
  change (p.update a next).marks = a.table.marks at bound
  have capacity := room (by rw [← bound]; exact active)
  unfold Pairing.update
  split
  · simp only [Table.wrote]
    split <;> simp <;> omega
  · omega

theorem child_exact (linked : Implements lib) (next : Option Slot) (loaded : p.Loaded a)
    (room : Space a) :
    lib.setSlot (p.update a next) p.child.index (.link p.parent) =
      some (p.attach a next).table := by
  have hit : (p.update a next).rows.read p.child.index = some p.low := by
    rw [Pairing.update_rows loaded, Rows.other (Var.index_ne loaded.apart), loaded.child]
  rw [linked.setSlot hit _ (update_space loaded room next), Table.setSlot, Table.edit, hit]
  rfl

theorem rows_exact (linked : Implements lib) (i : Inputs) (loses : Bool) (next : Option Slot)
    (loaded : p.Loaded a) (room : Space a) (safe : CanBump p) :
    updateRows.run (runtime lib) 0 (next, i.locals a p loses) =
      some (.value (), next, i.locals (p.attach a next) p loses) := by
  have first := update_exact lib i loses next loaded room safe
  rw [updateRows, Fallible.run, Fallible.run, first]
  simp [Fallible.run, Fallible.proceed, runtime, meaning, act, unary, read, dest, resolve,
    Ref.get, Ref.set, Prove.Source.Typed.Term.eval, Inputs.locals, Inputs.positionsEnv, Inputs.rootsEnv,
    child_exact linked next loaded room]
  rfl

end Blood.Compiler.Infer.Rule
