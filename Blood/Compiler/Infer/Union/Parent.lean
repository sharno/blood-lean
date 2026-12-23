import Blood.Compiler.Infer.Union.Select

namespace Blood.Compiler.Infer.Rule
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Fallible Stmt Transfer thenDo dropBindings)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {lib : Library} {p : Pairing} {a : Arena}

/-- The caller must have enough append capacity if an undo log is open. -/
def Space (a : Arena) : Prop := a.table.marks ≠ [] → a.table.undo.length + 2 < 2^64

/-- This operational check is derived from the class-size invariant for
well-formed tables. Only ties need an increment. -/
def CanBump (p : Pairing) : Prop := p.high.rank = p.low.rank → p.high.rank.toNat + 1 < 2^8

/-- The parent update is skipped if both the label and rank are unchanged. -/
theorem update_idle (lib : Library) (i : Inputs) (a : Arena) (p : Pairing) (loses : Bool)
    (diff : p.high.rank ≠ p.low.rank) :
    updateParent.run (runtime lib) 0 (none, i.locals a p loses) =
      some (.normal, none, i.locals a p loses) := by
  rw [updateParent, Stmt.run]
  simp [Prove.Source.Typed.Term.eval, runtime, meaning, read, resolve, Ref.get, select, Inputs.locals, diff]

/-- For an active update, the single logged row is the one preceding
both writes. Storing a new kind and incrementing the byte are independent. -/
theorem update_active (lib : Library) (i : Inputs) (loses : Bool) (next : Option Slot)
    (loaded : p.Loaded a) (room : Space a) (safe : CanBump p)
    (active : (next.isSome || decide (p.high.rank = p.low.rank)) = true) :
    updateParent.run (runtime lib) 0 (next, i.locals a p loses) =
      some (.normal, next, i.locals { a with table := p.update a next } p loses) := by
  obtain ⟨s, r⟩ := Rows.read_iff.mp loaded.parent
  obtain ⟨hs, es⟩ := List.getElem?_eq_some_iff.mp s
  obtain ⟨hr, er⟩ := List.getElem?_eq_some_iff.mp r
  have slots : a.table.rows.slots.set p.parent.index p.high.slot = a.table.rows.slots := by
    rw [← es, List.set_getElem_self]
  have ranks : a.table.rows.ranks.set p.parent.index p.high.rank = a.table.rows.ranks := by
    rw [← er, List.set_getElem_self]
  have savedOk : a.table.marks ≠ [] → a.table.undo.length + 1 < 2^64 :=
    fun h => Nat.lt_trans (Nat.lt_succ_self _) (room h)
  have bumped : p.high.rank = p.low.rank → p.high.rank.toNat + 1 < 2^8 := safe
  simp only [Pairing.update, active, ↓reduceIte]
  cases next <;> by_cases tied : p.high.rank = p.low.rank <;>
    by_cases marked : a.table.marks = [] <;>
    simp_all [updateParent, Stmt.run, thenDo, runtime, meaning, Prove.Source.Typed.Term.eval,
      Prove.Source.Typed.Actuals.eval, saved, act, select, prepend, dropBindings, unary, binary, invoke,
      read, dest, resolve, Ref.get, Ref.set, Inputs.locals, Inputs.positionsEnv, Inputs.rootsEnv,
      Table.wrote, Rows.set, Pairing.winner]
  all_goals rw [← tied]

theorem update_exact (lib : Library) (i : Inputs) (loses : Bool) (next : Option Slot)
    (loaded : p.Loaded a) (room : Space a) (safe : CanBump p) :
    updateParent.run (runtime lib) 0 (next, i.locals a p loses) =
      some (.normal, next, i.locals { a with table := p.update a next } p loses) := by
  by_cases active : (next.isSome || decide (p.high.rank = p.low.rank)) = true
  · exact update_active lib i loses next loaded room safe active
  cases next with
  | some => simp at active
  | none =>
    simp at active
    simpa [Pairing.update, active] using update_idle lib i a p loses active

end Blood.Compiler.Infer.Rule
