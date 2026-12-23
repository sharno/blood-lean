import Blood.Compiler.Own.Euler.Roots

namespace Blood.Compiler.Own.Euler
open Prove.Source (Ref resolve Environment)
open Prove.Source.Typed (Language Meaning Mutable Effects Flow Result Cmd)
open Surface (Expr)
open Prove.Source.Typed (unbind follow each loop)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {d : Input} {r id : Id} {k : Nat} {w : Work} {s : Ledger} {cell : Cell}

/-- Initialization uses fresh stacks and clock 1. Only the updated
parameter survives when the three local variables leave scope. -/
theorem initialized (input : Tree) (budget : Nat) :
    program.body.run semantics budget (input, ()) =
      unbind (unbind (unbind (each (root.run semantics budget)
        input.roots ([], [], 1, input, ())))) := rfl

/-- Full mutable execution on a forest, with any sufficient loop
budget. Stale timestamps are allowed throughout the initial table. -/
theorem executed {f : Forest} {budget : Nat}
    (layout : f.embeds d.cells = true) (order : d.roots = f.roots)
    (enough : f.ticks ≤ budget) (room : 1 + f.ticks < 2^32)
    (prior : Id → Stamp) :
    program.body.run semantics budget (⟨d.cells, d.roots, prior⟩, ()) =
      some (.normal, d.tree (f.walk ⟨1, prior⟩), ()) := by
  rw [initialized]
  change unbind (unbind (unbind (each (root.run semantics budget)
    d.roots (d.state (.roots []) ⟨1, prior⟩)))) = _
  rw [order, outer layout enough room]
  rfl

/-- Return all columns available to the two checked query bodies. -/
def Tree.rows (t : Tree) : List Row :=
  t.cells.mapIdx fun i cell => ⟨cell.addr, t.marks ⟨i⟩⟩

/-- Require agreement with the full source program and a normal return. -/
def run (source : String) (input : Tree) : Option Tree :=
  (program.checked source semantics (2 * input.cells.length) (input, ())).map Prod.fst

variable {text : String} {table : Table} {f : Forest}

/-- The checked source finishes and changes only the timestamp fields.
The resulting ledger equals the recursive specification pointwise. -/
theorem exact_run (parsed : Surface.parse text = some program.erase) (ok : Valid table f)
    (prior : Id → Stamp) :
    run text ⟨table, f.roots, prior⟩ =
      some ⟨table, f.roots, (f.walk ⟨1, prior⟩).stamps⟩ := by
  have enough := Nat.le_of_eq ok.ticks
  have room : 1 + f.ticks < 2^32 := by rw [ok.ticks]; exact ok.room
  have ran := executed (d := ⟨table, f.roots⟩) ok.layout rfl enough room prior
  unfold run Prove.Source.Typed.Procedure.checked
  simp only [parsed, guard, ite_true, Option.bind_eq_bind]
  erw [ran]
  rfl

/-- The interpreter on two separate vectors refines the paired cursor
machine. Its guard, both pops, both additions and each indexed access
are included in the checked computation. -/
theorem implements (parsed : Surface.parse text = some program.erase) (ok : Valid table f)
    (prior : Id → Stamp) :
    (run text ⟨table, f.roots, prior⟩).map Tree.rows = finish table f.roots prior := by
  rw [exact_run parsed ok, ok.completes]
  rfl

end Blood.Compiler.Own.Euler
